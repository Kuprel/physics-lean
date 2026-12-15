// Run with node --test map/tools/catalogue.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), vm = require('node:vm'), path = require('node:path');
const { readTasks, theoremIndex, checkBranches, taskGroups } = require('./catalogue');

test('a MapID and prose suffice for a proof task or a new research question', () => {
  const text = [
    'SOME TOPIC', '', 'H', '  A proof task.', '',
    'BONUS RESEARCH QUESTIONS', 'ANOTHER TOPIC', '',
    'H', '  First question', '  continued. Further details.', '',
    'H', '  Second question.'
  ].join('\n');
  const parse = s => readTasks(s, [{ id: 'H' }]);
  const tasks = parse(text);
  assert.equal(tasks[0].id, undefined);
  assert.match(tasks[1].id, /^rq-/);
  assert.notEqual(tasks[1].id, tasks[2].id);
  assert.equal(tasks[1].title, 'First question continued.');
  assert.equal(tasks[1].text, 'First question continued. Further details.');
  assert.equal(tasks[1].line, 9);
  assert.equal(parse(text.replace('question\n  continued', 'question continued'))[1].id, tasks[1].id);
  assert.throws(() => parse(text + '\n\nH\n  Second question.'), /Duplicate research ID/);
  assert.throws(() => parse(text.replace('H\n  A proof', 'missing\n  A proof')), /known MapID/);
});

test('custom links follow the question when two entries under one MapID change order', () => {
  const parse = entries => readTasks('BONUS RESEARCH QUESTIONS\nSOME TOPIC\n' +
    entries.map(s => 'bell\n  ' + s).join('\n\n'), [{ id: 'bell' }]).map(t => t.id);
  const first = 'Find the critical visibility.', second = 'Can enough copies reveal nonlocality?';
  assert.deepEqual(parse([first, second]), ['rq-projective-visibility', 'rq-many-copy-nonlocality']);
  assert.deepEqual(parse([second, first]), ['rq-many-copy-nonlocality', 'rq-projective-visibility']);
  assert.deepEqual(parse([second]), ['rq-many-copy-nonlocality']);
});

test('theorem search keeps nearest ties across statements, definitions and proofs', () => {
  const d = (uses = [], stmt = [], kind = 'theorem') => ({ uses, stmt, kind, line: 1 });
  const rows = theoremIndex([{ id: 'a', lean: ['A'] }, { id: 'b', lean: ['B'] }], {
    A: d(['D', 'B']), B: d([], ['D']), D: d(['C'], [], 'def'), C: d(['D']), E: d()
  });
  assert.deepEqual(rows, [
    ['A', 1, 0, ['a']], ['B', 1, 0, ['b']], ['C', 1, 2, ['a', 'b']], ['E', 1, -1, []]
  ]);
});

test('the overview and both queues agree with the checked-in data', () => {
  const read = name => fs.readFileSync(path.join(__dirname, '..', name), 'utf8');
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'branches', 'catalogue-data', 'formal', 'status-data'])
    vm.runInContext(read(file + '.js'), ctx);
  const { MAP_NODES: nodes, MAP_BRANCHES: branches, MAP_TASKS: tasks, MAP_THEOREMS: rows,
    MAP_LEAN: lean, MAP_STATUS: status } = ctx.window;
  checkBranches(branches, nodes);
  assert.equal(branches.length, 6);
  assert.equal(branches.flatMap(b => Object.keys(b.landmarks)).length, 30);
  assert.deepEqual(readTasks(read('../TODO'), nodes), JSON.parse(JSON.stringify(tasks)));
  const research = tasks.filter(t => t.id), proofs = tasks.filter(t => !t.id);
  assert.equal(research.length, status.history.at(-1).todoBonus);
  assert.equal(proofs.length, status.history.at(-1).todoProofs);
  assert.deepEqual({ proofs: taskGroups(proofs), research: taskGroups(research) },
    JSON.parse(JSON.stringify(status.queues)));
  const lines = read('../lean/BonusTargets.lean').split(/\r?\n/);
  const linked = research.filter(t => t.target);
  assert.equal(linked.length, lines.filter(line => /^-- \d+\. /.test(line)).length);
  assert.equal(new Set(linked.map(t => t.target)).size, linked.length);
  for (const { target, targetLine } of linked)
    assert.equal(lines[targetLine - 1].match(/^def (\w+)\b/)?.[1], target);
  assert.equal(rows.length, lean.theorems);
  assert.equal(new Set(rows.map(row => row[0])).size, lean.theorems);
  const ids = new Set(nodes.map(n => n.id));
  for (const [, line, steps, parents] of rows) {
    assert.ok(line > 0);
    assert.equal(steps === -1, !parents.length);
    assert.ok(parents.every(id => ids.has(id)));
  }
});
