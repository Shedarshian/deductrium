import assert from 'node:assert/strict';
import test from 'node:test';
import { ASTMgr } from '../js/fs/astmgr.js';
import { ASTParser } from '../js/fs/astparser.js';
import { initFormalSystem } from '../js/fs/initial.js';
import { ruleCommand, withCommandDom } from './command-harness.mjs';

const parser = new ASTParser();
const astmgr = new ASTMgr();

function system(formula) {
    const { fs } = initFormalSystem(true);
    fs.fastmetarules = 'cvuqe><:#zZQR';
    if (formula) fs.addHypothese(parser.parse(formula));
    return fs;
}

test('existential splitting reproduces the four quantified projection steps', async () => {
    const body = '(((q@N)&(r@N))&lt(r,n))&(m=(q*n+r))';
    const fs = system(`Eq:Er:(${body})`);
    const original = fs.propositions[0];
    const cmd = ruleCommand(fs, ['esplit']);
    await withCommandDom(async () => {
        await cmd.execCmdBuffer();
        await cmd.onClickSubAst('p0', 'q');
    });

    const outputs = fs.propositions.slice(1);
    assert.equal(fs.propositions[0], original);
    assert.deepEqual(outputs.map(p => p.from.deductionIdx), [
        'vv>::.&1,.&1,.&1', 'vv>::.&1,.&1,.&2', 'vv>:.&1,.&2', 'vv>.&2'
    ]);
    assert.deepEqual(outputs[0].from.replaceValues.map(value => parser.stringifyTight(value)),
        ['q', 'r', 'q@N', 'r@N', 'lt(r,n)', 'm=((q*n)+r)']);
    const replay = system();
    for (const [i, leaf] of ['q@N', 'r@N', 'lt(r,n)', 'm=(q*n+r)'].entries()) {
        const step = outputs[i];
        assert.deepEqual(step.from.conditionIdxs, []);
        assert.ok(astmgr.equal(step.value, parser.parse(`Vq:Vr:((${body})>(${leaf}))`)));
        const index = replay.deduct(step.from);
        assert.ok(astmgr.equal(replay.propositions[index].value, step.value));
    }

    cmd.cmdBuffer = ['undo'];
    await withCommandDom(() => cmd.execCmdBuffer());
    assert.deepEqual(fs.propositions, [original]);
});

test('a right-nested conjunction splits in order without descending into quantified leaves', async () => {
    const fs = system('Ex:((x=x)&((x=y)&Ey:((x=y)&(y=y))))');
    const cmd = ruleCommand(fs, ['esplit p0']);
    await withCommandDom(() => cmd.execCmdBuffer());
    assert.deepEqual(fs.propositions.slice(1).map(p => p.from.deductionIdx), [
        'v>.&1', 'v>:.&2,.&1', 'v>:.&2,.&2'
    ]);
    const result = fs.propositions.at(-1).value;
    assert.ok(astmgr.equal(result.nodes[1].nodes[1], parser.parse('Ey:((x=y)&(y=y))')));
});

test('a nonmatching selection leaves the command ready to choose another theorem', async () => {
    for (const formula of ['Vx:((x=x)&(x=x))', 'Ex:(x=x)', 'E!x:((x=x)&(x=x))']) {
        const fs = system(formula);
        const before = fs.propositions;
        const cmd = ruleCommand(fs, ['esplit', 'p0']);
        await withCommandDom(() => cmd.execCmdBuffer());
        assert.equal(fs.propositions, before);
        assert.equal(fs.propositions.length, 1);
        assert.deepEqual(cmd.cmdBuffer, ['esplit']);
    }
});

test('a locked projection leaves no partial steps or undo record', async () => {
    const fs = system('Ex:((x=x)&(x=y))');
    const before = fs.propositions;
    const cmd = ruleCommand(fs, ['esplit', 'p0']);
    cmd.gui.deductions = cmd.gui.deductions.filter(name => name !== '.&2');
    await withCommandDom(() => cmd.execCmdBuffer());
    assert.equal(fs.propositions, before);
    assert.equal(fs.propositions.length, 1);
    assert.match(cmd.gui.hintText.innerText, /v>\.\&2/);
    assert.equal(cmd.undo, undefined);
});
