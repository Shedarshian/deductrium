import assert from 'node:assert/strict';
import test from 'node:test';
import { ASTParser } from '../js/fs/astparser.js';
import { FormalSystem } from '../js/fs/formalsystem.js';
import { SavesParser } from '../js/fs/savesparser.js';
import { GameSaveLoad } from '../js/saveload.js';
import { ruleCommand, withCommandDom } from './command-harness.mjs';

const parser = new ASTParser();
const saves = new SavesParser();

async function run(cmd, ...args) {
    cmd.cmdBuffer.push(...args);
    await cmd.execCmdBuffer();
    assert.deepEqual(cmd.cmdBuffer, []);
}

test('pruning retains the final proof and remaps its direct and transitive dependencies', async () => {
    await withCommandDom(async () => {
        const fs = new FormalSystem();
        fs.addDeduction('identity', parser.parse('$0⊢$0'), 'test');
        fs.addDeduction('join', parser.parse('$0,$1⊢$0&$1'), 'test');
        for (const name of ['C', 'A', 'B']) fs.addHypothese(parser.parse(name));
        const apply = (deductionIdx, ...conditionIdxs) => fs.deduct({ deductionIdx, conditionIdxs, replaceValues: [] });
        apply('identity', 0);
        apply('identity', 1);
        apply('identity', 2);
        apply('join', 4, 5);
        const before = structuredClone(fs.propositions);
        const cmd = ruleCommand(fs, []);
        const undo = { id: 'proof-undo-btn', disabled: true };
        cmd.gui.cmdBtns = [undo];

        await run(cmd, 'prune');
        assert.deepEqual(fs.propositions.map(p => p.from?.conditionIdxs), [undefined, undefined, [0], [1], [2, 3]]);
        assert.deepEqual(fs.propositions.at(-1).value, before.at(-1).value);
        assert.equal(undo.disabled, false);
        fs.addMacro('checked', 'test*');
        assert.equal(fs.deductions.checked.conditions.length, 2);
        await run(cmd, 'prune');
        await run(cmd, 'undo');
        assert.deepEqual(fs.propositions, before);
        assert.equal(undo.disabled, true);
    });
});

test('undo restores only the latest change and leaves later proof edits intact', async () => {
    await withCommandDom(async () => {
        const fs = new FormalSystem();
        for (const name of ['A', 'B']) fs.addHypothese(parser.parse(name));
        const cmd = ruleCommand(fs, []);

        await run(cmd, 'pop');
        await run(cmd, 'undo');
        assert.deepEqual(fs.propositions.map(p => p.value.name), ['A', 'B']);
        await run(cmd, 'pop');
        await run(cmd, 'clear');
        await run(cmd, 'pop');
        await run(cmd, 'undo');
        await run(cmd, 'undo');
        assert.deepEqual(fs.propositions.map(p => p.value.name), ['A']);

        await run(cmd, 'clear');
        fs.addHypothese(parser.parse('C'));
        await run(cmd, 'undo');
        assert.deepEqual(fs.propositions.map(p => p.value.name), ['C']);
    });
});

test('undo restores deleted rules, their declarations and their folder positions', async () => {
    await withCommandDom(async () => {
        const fs = new FormalSystem();
        fs.consts.add('owned');
        fs.addDeduction('dcowned', parser.parse('⊢owned=owned'), 'test*');
        const definition = fs.deductions.dcowned;
        saves.deserializeDeduction('example', fs, ['⊢owned=owned', 'test*', [['dcowned', [], []]]]);
        const cmd = ruleCommand(fs, []);
        cmd.gui.updateDeductionList = () => {};
        cmd.gui.deductions = ['< f >Folder::2::folder::-', 'example', 'dcowned'];
        const before = cmd.gui.deductions.slice();

        await run(cmd, 'del', 'example');
        await run(cmd, 'del', 'missing');
        await run(cmd, 'undo');
        assert.deepEqual(cmd.gui.deductions, before);
        assert.equal(fs.deductions.example.proof.length, 1);
        assert.equal(fs.getProofSteps(fs.deductions.example)[0].deductionIdx, 'dcowned');

        await run(cmd, 'del', 'example');
        await run(cmd, 'del', 'dcowned');
        assert.equal(fs.consts.has('owned'), false);
        assert.deepEqual(cmd.gui.deductions, ['< f >Folder::0::folder::-']);
        await run(cmd, 'undo');
        assert.equal(fs.deductions.dcowned, definition);
        assert.equal(fs.consts.has('owned'), true);
        assert.deepEqual(cmd.gui.deductions, ['< f >Folder::1::folder::-', 'dcowned']);
    });
});

test('manual saves discard undo and autosaves omit it while keeping it available', async t => {
    t.mock.timers.enable({ apis: ['setTimeout'] });
    await withCommandDom(async () => {
        const fs = new FormalSystem();
        fs.addHypothese(parser.parse('A'));
        const cmd = ruleCommand(fs, []);
        const game = {
            fsGui: cmd.gui,
            hyperGui: { world: { currentTile: [], localCamMat: { r: 1, x: 0, y: 0, z: 0 } } },
            ttGui: { getInhabitatArray: () => [] },
            rewards: [],
        };
        const storage = new Map();
        const originalStorage = Object.getOwnPropertyDescriptor(globalThis, 'localStorage');
        Object.defineProperty(globalThis, 'localStorage', { configurable: true, value: { setItem: storage.set.bind(storage) } });
        t.after(() => {
            if (originalStorage) Object.defineProperty(globalThis, 'localStorage', originalStorage);
            else delete globalThis.localStorage;
        });
        const saveLoad = Object.assign(Object.create(GameSaveLoad.prototype), {
            storageKey: 'deductrium-save', stateChangeTimer: false, timeOut: 3000,
        });

        await run(cmd, 'clear');
        saveLoad.stateChange(game);
        t.mock.timers.tick(3000);
        const automaticSave = storage.get(saveLoad.storageKey);
        assert.deepEqual(JSON.parse(saveLoad.deserializeStr(automaticSave).split('-(=)-')[2]), [[], [], [], [[]], {}, [], []]);
        await run(cmd, 'undo');
        assert.equal(fs.propositions.length, 1);

        await run(cmd, 'clear');
        assert.equal(saveLoad.save(game), automaticSave);
        await run(cmd, 'undo');
        assert.equal(fs.propositions.length, 0);
    });
});
