import assert from 'node:assert/strict';
import test from 'node:test';
import { FSGui } from '../js/fs/gui.js';

// The folder bookkeeping of the rule list, without a DOM.
function list(items) {
    const gui = Object.create(FSGui.prototype);
    gui.deductions = items.slice();
    gui.updateDeductionList = () => { };
    return gui;
}
const F = (name, count, uuid) => `< f >${name}::${count}::${uuid}::-`;

test('a reward for a rule already inside a folder leaves it in place', () => {
    const gui = list([F('Q', 3, 'q'), 'dQ', 'dQ*', 'sQ', F('R', 1, 'r'), 'dR']);
    gui.addToDeductions('dQ*');
    assert.deepEqual(gui.deductions, [F('Q', 3, 'q'), 'dQ', 'dQ*', 'sQ', F('R', 1, 'r'), 'dR']);
    assert.deepEqual(gui.checkDeductionFolders(), []);
});

test('a new reward is still appended', () => {
    const gui = list([F('Q', 1, 'q'), 'dQ']);
    gui.addToDeductions('dQ/');
    assert.deepEqual(gui.deductions, [F('Q', 1, 'q'), 'dQ', 'dQ/']);
});

test('moving an existing rule to a new position updates both folders', () => {
    const gui = list([F('Q', 2, 'q'), 'dQ', 'dQ*', F('R', 1, 'r'), 'dR']);
    gui.addToDeductions('dQ*', 'dR');
    assert.deepEqual(gui.deductions, [F('Q', 1, 'q'), 'dQ', F('R', 2, 'r'), 'dR', 'dQ*']);
    assert.deepEqual(gui.checkDeductionFolders(), []);
});

test('nested folder overruns are reported', () => {
    const gui = list([F('R', 2, 'r'), 'dR', F('cpt', 3, 'c'), 'a', 'b', 'c']);
    assert.deepEqual(gui.checkDeductionFolders(), ['cpt ⊄ R']);
    assert.deepEqual(list([F('R', 5, 'r'), 'dR']).checkDeductionFolders(), ['R']);
});
