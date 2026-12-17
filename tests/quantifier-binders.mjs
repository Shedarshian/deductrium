import assert from 'node:assert/strict';
import test from 'node:test';
import { initFormalSystem } from '../js/fs/initial.js';
import { ASTParser } from '../js/fs/astparser.js';

// Upstream #40: a macro may quantify over a term parameter in an
// intermediate formula although its conclusion uses it only as a term.
const parser = new ASTParser();
const str = ast => parser.stringifyTight(ast);
function system() {
    const { fs } = initFormalSystem(true);
    fs.fastmetarules = 'cvuqe><:#zZQR';
    // ⊢ $x=$x, whose proof passes through (V$x:$x=$x)>($x=$x).
    fs.addDeduction('bindx', parser.parse('⊢$x=$x'), 'user', [
        { deductionIdx: 'a4', conditionIdxs: [], replaceValues: ['$x', '$x=$x', '$x'].map(s => parser.parse(s)) },
        { deductionIdx: 'a7', conditionIdxs: [], replaceValues: [parser.parse('$x')] },
    ]);
    return fs;
}

test('a variable instantiation of a parameter bound inside the proof is accepted without replay', () => {
    const fs = system();
    const idx = fs.deduct({ deductionIdx: 'bindx', conditionIdxs: [], replaceValues: [parser.parse('y')] });
    assert.equal(fs.propositions.length, 1);
    assert.equal(str(fs.propositions[idx].value), 'y=y');
});

test('a constant for a parameter bound inside the proof is rejected and leaves no trace', () => {
    const fs = system();
    assert.throws(() => fs.deduct({ deductionIdx: 'bindx', conditionIdxs: [], replaceValues: [parser.parse('{}')] }));
    assert.equal(fs.propositions.length, 0);
    // The scratch list and the cycle guard are restored for the next operation.
    fs.deduct({ deductionIdx: 'bindx', conditionIdxs: [], replaceValues: [parser.parse('y')] });
    assert.equal(fs.propositions.length, 1);
});

test('a binder in a deeper layer is checked when that layer is expanded', () => {
    const fs = system();
    fs.addDeduction('outer', parser.parse('⊢$z=$z'), 'user', [
        { deductionIdx: 'bindx', conditionIdxs: [], replaceValues: [parser.parse('$z')] },
    ]);
    // Applying outer checks outer's own layer only, like every lazy proof body.
    fs.deduct({ deductionIdx: 'outer', conditionIdxs: [], replaceValues: [parser.parse('{}')] });
    assert.equal(str(fs.propositions.at(-1).value), '{}={}');
    // Expanding it applies bindx with a constant, whose own layer binds the parameter.
    const before = fs.propositions.length;
    assert.throws(() => fs.deduct({ deductionIdx: 'outer', conditionIdxs: [], replaceValues: [parser.parse('{}')] }, 'inline'));
    assert.equal(fs.propositions.length, before);
    fs.deduct({ deductionIdx: 'outer', conditionIdxs: [], replaceValues: [parser.parse('y')] }, 'inline');
    assert.equal(str(fs.propositions.at(-1).value), 'y=y');
});

test('a term parameter with no binder in the proof still accepts constants', () => {
    const fs = system();
    fs.addDeduction('plain', parser.parse('⊢$x=$x'), 'user', [
        { deductionIdx: 'a7', conditionIdxs: [], replaceValues: [parser.parse('$x')] },
    ]);
    fs.deduct({ deductionIdx: 'plain', conditionIdxs: [], replaceValues: [parser.parse('{}')] });
    assert.equal(str(fs.propositions.at(-1).value), '{}={}');
});

function wide(fs, width) {
    // One layer of many steps that all use the term parameter.
    fs.addDeduction('wide', parser.parse('⊢$x=$x'), 'user', Array.from({ length: width }, () =>
        ({ deductionIdx: 'a7', conditionIdxs: [], replaceValues: [parser.parse('$x')] })));
}

test('a passed binder check is cached', () => {
    const fs = system();
    wide(fs, 80);
    fs.deduct({ deductionIdx: 'wide', conditionIdxs: [], replaceValues: [parser.parse('{}')] });
    assert.equal(str(fs.propositions.at(-1).value), '{}={}');
    // A passed check is reused for any other non-variable term.
    let replays = 0;
    const add = fs.checkingBinders.add.bind(fs.checkingBinders);
    fs.checkingBinders.add = d => { replays++; return add(d); };
    fs.deduct({ deductionIdx: 'wide', conditionIdxs: [], replaceValues: [parser.parse('S({})')] });
    assert.equal(replays, 0);
});

test('the replay budget still bounds the check itself', () => {
    const fs = system();
    wide(fs, 80);
    fs.binderReplayLimits = { ...fs.binderReplayLimits, operations: 20 };
    assert.throws(() => fs.deduct({ deductionIdx: 'wide', conditionIdxs: [], replaceValues: [parser.parse('{}')] }), /budget/);
    assert.equal(fs.propositions.length, 0);
    fs.deduct({ deductionIdx: 'wide', conditionIdxs: [], replaceValues: [parser.parse('y')] });
    assert.equal(str(fs.propositions.at(-1).value), 'y=y');
});
