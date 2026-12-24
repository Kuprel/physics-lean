// Run with node --test map/tools/catalogue.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), vm = require('node:vm'), path = require('node:path');
const { todoCounts, readTasks, theoremIndex, checkBranches, orderSolved } = require('./catalogue');
const { isTarget, loadMap } = require('./registry');

test('every open question resolves to its current source and Lean declaration', () => {
  const { MAP_NODES: nodes } = loadMap();
  const byId = new Map(nodes.map(n => [n.id, n]));
  const read = name => fs.readFileSync(path.join(__dirname, '../..', name), 'utf8');
  const questions = readTasks(read('todo.txt'), nodes).filter(t => t.id);
  assert.equal(questions.length, nodes.filter(n => n.k === 'op').length);
  for (const { id, target, targetFile, targetLine } of questions) {
    const node = byId.get(id);
    assert.ok(isTarget(targetFile.slice(5)), id);
    assert.equal(node.targetRef, targetFile.slice(5, -5) + ':UnsolvedTargets.' + target);
    const lines = read(targetFile).split(/\r?\n/);
    assert.equal(lines[targetLine - 2], '-- ' + node.code + ' ' + id);
    assert.equal(lines[targetLine - 1].match(/^def (\w+)\b/)?.[1], target);
  }
});

function loadCatalogue(ctx) {
  for (const file of ['../../links.js', '../catalogue.js'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, file), 'utf8'), ctx);
}

test('an open problem keeps its stable ID and Lean target when TODO is reordered', () => {
  const nodes = [
    { id: 'bell', k: 'pr' }, { id: 'extension', k: 'pr' },
    { id: 'visibility', k: 'op', t: 'Visibility', target: 'visibility' },
    { id: 'multiple', k: 'op', t: 'Multiple copies', target: 'manyCopyNonlocality' }
  ];
  const parse = (entries, supplied = nodes) => readTasks([
    'CRITICAL PATH', 'bell', '  A proof task.',
    'ASSUMPTIONS', 'OTHER SOLVED', 'extension', '  An extension.',
    'UNSOLVED', ...entries
  ].join('\n'), supplied);
  const first = 'visibility\n  First question\n  continued.', second = 'multiple\n  A second question.';
  const tasks = parse([first, second]);
  assert.equal(tasks[2].text, 'First question continued.');
  assert.equal(tasks[2].target, 'visibility');
  assert.equal(tasks[2].line, 9);
  assert.throws(() => parse(['QUANTUM', first, second]), /known MapID/);
  assert.deepEqual(parse([second, first]).slice(2).map(t => t.id), ['multiple', 'visibility']);
  assert.throws(() => parse([first]), /missing from TODO/);
  assert.throws(() => parse([first, first]), /Duplicate research ID/);
  assert.throws(() => parse(['bell\n  Open?']), /Expected an open problem/);
  assert.throws(() => parse(['absent\n  Open?']), /known MapID/);
  assert.throws(() => parse([first, second], nodes.map(n => ({ ...n, target: 'visibility' }))), /repeated Lean target/);
  assert.throws(() => parse([first, second], nodes.map(n => ({ ...n, target: 'noSuchTarget' }))), /Missing/);
  assert.throws(() => parse([first, second], nodes.map(n => ({ ...n, k: 'op' }))), /Proof task needs/);
});

test('one TODO heading groups work across sections without adding critical tasks', () => {
  const nodes = [{id: 'bell', k: 'pr'}, {id: 'visibility', k: 'op', t: 'Visibility', target: 'visibility'}];
  const text = [
    'CRITICAL PATH', 'bell', '  1. Prerequisite', '  → visibility',
    '  Other Solved', '    1. Extension', '    2. Example',
    'ASSUMPTIONS', 'OTHER SOLVED', 'UNSOLVED', 'visibility', '  Question.'
  ].join('\n');
  const tasks = readTasks(text, nodes);
  assert.equal(tasks.length, 2);
  assert.equal(tasks[0].parts.length, 1);
  assert.deepEqual(tasks[0].goals, ['visibility']);
  assert.deepEqual(tasks[0].other.parts.map(t => t.title), ['Extension', 'Example']);
  assert.equal(todoCounts(text, nodes).proofs, 1);
  assert.throws(() => readTasks(text.replace('UNSOLVED', 'bell\n  Extra\nUNSOLVED'), nodes), /Group repeated TODO ID bell/);
  assert.throws(() => readTasks(text.replace('  → visibility\n', ''), nodes), /Invalid Other Solved/);
});

test('a completed critical path can omit both empty opening sections', () => {
  const nodes = [{ id: 'bell', k: 'pr' }, { id: 'visibility', k: 'op', t: 'Visibility', target: 'visibility' }];
  const text = ['SOLVED', '======', '', 'bell', '  A proof.', '',
    'UNSOLVED', '========', 'visibility', '  A question.'].join('\n');
  assert.deepEqual(readTasks(text, nodes).map(t => [t.section, t.line]), [['Solved', 4], ['Unsolved', 9]]);
  assert.deepEqual(todoCounts(text, []),
    { open: 2, done: 0, proofs: 1, unsolved: 1, critical: 0, assumptions: 0 });
});

test('an unsolved-only TODO keeps exact question positions and has no proof backlog', () => {
  const nodes = [
    { id: 'multiple', code: 'U2', k: 'op', t: 'U2 · Multiple copies', target: 'manyCopyNonlocality' },
    { id: 'visibility', code: 'U1', k: 'op', t: 'U1 · Visibility', target: 'visibility' }
  ];
  const text = ['UNSOLVED', '========', '', 'visibility', '  A question.', '',
    'multiple', '  Another question.'].join('\n');
  assert.deepEqual(readTasks(text, nodes).map(t => [t.id, t.target, t.line]),
    [['visibility', 'visibility', 4], ['multiple', 'manyCopyNonlocality', 7]]);
  assert.deepEqual(todoCounts(text, []),
    { open: 2, done: 0, proofs: 0, unsolved: 2, critical: 0, assumptions: 0 });
  const numbered = text.replace('visibility', 'U1: visibility').replace('multiple', 'U2: multiple');
  assert.deepEqual(readTasks(numbered, nodes), readTasks(text, nodes));
  assert.deepEqual(todoCounts(numbered, []), todoCounts(text, []));
  assert.throws(() => readTasks(numbered.replace('U2:', 'U1:'), nodes), /Incorrect unsolved code/);
  assert.throws(() => readTasks(numbered.replace('U1: visibility', 'U2: multiple'), nodes), /Incorrect unsolved code/);
  assert.throws(() => readTasks(text.split('multiple')[0], nodes), /missing from TODO/);
  assert.throws(() => readTasks(text + '\nSOLVED', nodes), /Unexpected TODO section/);
});

test('history counts each TODO task even when its ID lands before its map node', () => {
  const todo = [
    'CRITICAL PATH', 'SHARED INPUTS', 'new-input', '  First task.', '  Its continuation.',
    'new-input', '  A separate task.', 'OTHER SOLVED', 'FIELDS', 'other-id', '  Extension.',
    'UNSOLVED', 'FIELDS', 'open-problem', '  Research question.'
  ].join('\n');
  const expected = { open: 4, done: 0, critical: 2, proofs: 3, unsolved: 1 };
  assert.deepEqual(todoCounts(todo, []), expected);
  assert.deepEqual(todoCounts(todo, [{ id: 'new-input' }]), expected);
});

test('both solved lists retain difficulty order regardless of research links', () => {
  const nodes = ['easy', 'base', 'result', 'other', 'extra'].map(id => ({ id, k: 'pr' }));
  nodes.push({ id: 'q', k: 'op', t: 'Q', target: 'visibility', related: ['other'] },
    { id: 'r', k: 'op', t: 'R', target: 'manyCopyNonlocality', related: ['result'] });
  const model = { byId: Object.fromEntries(nodes.map(n => [n.id, n])), info: {} };
  for (const {id} of nodes) model.info[id] = {
    ancestors: new Set(id === 'result' ? ['base'] : []),
    descendants: new Set(id === 'base' ? ['result'] : [])
  };
  // The math result still has to move behind its prerequisite. The physics
  // entry with a research link stays after the easier entry without one.
  const text = ['SOLVED PURE', '===========', 'easy', '  Easy.', 'result', '  Result.', 'base', '  Base.', '',
    'UNSOLVED PURE', '=============', 'r', '  Another question.', '',
    'SOLVED', '======', 'extra', '  Extra.', 'other', '  Other.', '',
    'UNSOLVED', '========', 'q', '  Question.'].join('\n');
  const parse = t => readTasks(t, nodes);
  const ordered = orderSolved(text, parse(text), model);
  assert.deepEqual(parse(ordered).map(t => [t.parent, t.section]), [
    ['easy', 'Solved Pure'], ['base', 'Solved Pure'], ['result', 'Solved Pure'], ['r', 'Unsolved Pure'],
    ['extra', 'Solved'], ['other', 'Solved'], ['q', 'Unsolved']
  ]);
  assert.equal(orderSolved(ordered, parse(ordered), model), ordered);
  assert.deepEqual(todoCounts(ordered, nodes), {
    open: 7, done: 0, proofs: 5, unsolved: 2, critical: 0, assumptions: 0, solvedPure: 3, unsolvedPure: 1
  });
  const current = value => value.replace(/^(UN)?SOLVED( PURE)?\n=+$/gm, (_, un, pure) => {
    const title = (pure ? 'MATH ' : 'PHYSICS ') + (un || '') + 'SOLVED';
    return title + '\n' + '='.repeat(title.length);
  });
  const renamed = current(text);
  assert.deepEqual(parse(renamed), parse(text));
  assert.deepEqual(todoCounts(renamed, nodes), todoCounts(text, nodes));
  assert.equal(orderSolved(renamed, parse(renamed), model), current(ordered));
  assert.equal(orderSolved(current(ordered), parse(current(ordered)), model), current(ordered));
  assert.throws(() => parse(text.replace('result\n', 'other\n')), /repeated TODO/);
  assert.throws(() => parse(text.replace('\nr\n', '\nq\n')), /Duplicate research/);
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

test('the two solved queues can precede both question queues without renumbering', () => {
  const nodes = [
    {id: 'm', k: 'pr'}, {id: 'p', k: 'pr'},
    {id: 'x', k: 'op', t: 'X', target: 'visibility'},
    {id: 'y', k: 'op', t: 'Y', target: 'manyCopyNonlocality'}
  ];
  const math = 'MATH SOLVED\nm\n  Math.', physics = 'PHYSICS SOLVED\np\n  Physics.';
  const first = 'MATH UNSOLVED\nx\n  First?', last = 'PHYSICS UNSOLVED\ny\n  Last?';
  for (const parts of [[math, physics, first, last], [math, first, physics, last]]) {
    const text = parts.join('\n'), tasks = readTasks(text, nodes);
    assert.deepEqual(tasks.map(t => t.line), [2, 5, 8, 11]);
    assert.deepEqual(tasks.filter(t => t.id).map(t => t.id), ['x', 'y']);
    assert.deepEqual(tasks.filter(t => !t.id).map(t => t.section), ['Solved Pure', 'Solved']);
    assert.equal(todoCounts(text, nodes).unsolved, 2);
  }
  assert.throws(() => readTasks([math, physics, last, first].join('\n'), nodes), /Unexpected TODO/);
  assert.throws(() => readTasks([math, physics, physics, first, last].join('\n'), nodes), /Unexpected TODO/);
});

test('the overview and TODO sections agree with the checked-in data', () => {
  const read = name => fs.readFileSync(path.join(__dirname, '..', name), 'utf8');
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'branches', 'tasks', 'catalogue-data', 'registry', 'formal', 'status-data', 'inputs'])
    vm.runInContext(read(file + '.js'), ctx);
  const { MAP_NODES: nodes, MAP_BRANCHES: branches, MAP_TASKS: tasks, MAP_THEOREMS: rows,
    MAP_LEAN: lean, MAP_STATUS: status } = ctx.window;
  checkBranches(branches, nodes);
  assert.ok(branches.every(b => [4, 5].includes(Object.keys(b.landmarks).length) && b.more.length > 0));
  const problems = nodes.filter(n => n.k === 'op');
  const visible = ctx.window.MAP_RESEARCH.flatMap(g => g.questions.map(q => q.id));
  assert.deepEqual([...visible].sort(), [...problems.map(n => n.id)].sort());
  assert.ok(Object.values(ctx.window.MAP_TOPICS).flat().every(id => visible.includes(id)));
  assert.ok(problems.every(q => q.related.length && !q.d?.length));
  assert.ok(nodes.every(n => !n.d?.some(id => visible.includes(id))));
  assert.deepEqual(readTasks(read('../todo.txt'), nodes), JSON.parse(JSON.stringify(tasks)));
  const research = tasks.filter(t => t.id), proofs = tasks.filter(t => !t.id);
  const open = read('../lean/results.tsv').trim().split(/\r?\n/)
    .map(row => row.split('\t')).filter(([tag, , file]) => /^U\d+$/.test(tag) && isTarget(file));
  assert.equal(open.length, research.length);
  assert.deepEqual(open.map(row => row[0]),
    Array.from({ length: 32 }, (_, i) => 'U' + (i + 1))
      .filter(code => code !== 'U6'));
  for (const [i, task] of research.entries()) {
    const code = open[i][0];
    assert.equal(read('../todo.txt').split(/\r?\n/)[task.line - 1], code + ': ' + task.id);
    assert.equal(ctx.window.MAP_REGISTRY[task.id], code, task.id);
    assert.deepEqual(open[i], [code, 'UnsolvedTargets.' + task.target,
      task.targetFile.slice('lean/'.length), task.id]);
  }
  assert.equal(proofs.filter(t => t.section === 'Critical Path').length, status.history.at(-1).todoCritical);
  const latest = status.history.at(-1);
  assert.equal(proofs.filter(t => t.section === 'Solved').length, latest.todoOtherSolved - latest.todoSolvedPure);
  assert.equal(proofs.filter(t => t.section === 'Solved Pure').length, latest.todoSolvedPure);
  const assumptions = proofs.filter(t => t.section === 'Assumptions');
  assert.equal(assumptions.length, status.history.at(-1).todoAssumptions);
  assert.deepEqual([...new Set(assumptions.map(t => t.parent))], [...status.assumptionIds]);
  assert.ok(tasks.every(t => (t.section === 'Assumptions') === t.parent.startsWith('given-')));
  for (const t of proofs)
    assert.ok(!t.goals && !t.other && !t.parts, t.parent);
  assert.ok(tasks.every(t => !Object.hasOwn(t, 'group')));
  assert.ok(research.every(t => t.section === 'Unsolved'));
  assert.equal(research.length, status.history.at(-1).todoUnsolved);
  assert.equal(proofs.length, status.history.at(-1).todoProofs);
  assert.deepEqual([...research.map(t => t.id)].sort(), [...visible].sort());
  const sources = new Map(['math', 'physics'].map(layer => {
    const path = 'lean/' + layer + '/UnsolvedTargets.lean';
    return [path, read('../' + path).split(/\r?\n/)];
  }));
  const { proofTargets, resolve } = require('../ids');
  const byId = Object.fromEntries(nodes.map(n => [n.id, n]));
  for (const t of proofs.filter(t => t.proofId)) {
    const spec = proofTargets[t.proofId];
    assert.ok(['Critical Path', 'Solved', 'Solved Pure'].includes(t.section));
    assert.equal(t.parent, spec.parent);
    assert.equal(t.target, spec.target);
    const lines = sources.get(t.targetFile);
    assert.ok(lines, t.targetFile);
    assert.equal(lines[t.targetLine - 1].match(/^def (\w+)\b/)?.[1], t.target);
    for (const id of [t.proofId, ...spec.aliases])
      for (const prefix of ['', 'research/', 'proofs/', 'rq-'])
        assert.equal(resolve(prefix + id, byId, ctx.window.MAP_TOPICS), 'proofs/' + t.proofId);
  }
  const linked = research.filter(t => t.target);
  assert.equal(linked.length, [...sources.values()].flat().filter(line => /^-- U\d+ /.test(line)).length);
  assert.equal(new Set(linked.map(t => t.target)).size, linked.length);
  for (const [i, { id, target, targetFile, targetLine }] of linked.entries()) {
    const lines = sources.get(targetFile);
    assert.ok(lines, targetFile);
    if (id === 'yang-mills-gap') assert.equal(target, 'yangMillsGap');
    assert.equal(lines[targetLine - 1].match(/^def (\w+)\b/)?.[1], target);
    assert.equal(lines[targetLine - 2], '-- ' + open[i][0] + ' ' + id, target);
  }
  assert.equal(rows.length, lean.theorems);
  assert.equal(new Set(rows.map(row => row[0])).size, lean.theorems);
  const ids = new Set(nodes.map(n => n.id));
  for (const [, line, steps, parents] of rows) {
    assert.ok(line > 0);
    assert.equal(steps === -1, !parents.length);
    assert.ok(parents.every(id => ids.has(id)));
  }
});

test('open and solved questions share a centered row with a label below', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'tasks', 'registry', 'inputs'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_NODES: nodes, MAP_TASKS: tasks } = ctx.window;
  const { byId, G, W, H, headings } = require('../layout').compute(nodes);
  const questions = nodes.filter(n => n.code.startsWith('U')).sort((a, b) => +a.code.slice(1) - +b.code.slice(1));
  const openIds = questions.filter(n => !n.solved).map(n => n.id);
  assert.deepEqual(openIds, tasks.filter(t => t.id).map(t => t.id));
  const row = questions.map(n => byId[n.id]);
  const labels = headings.filter(h => h.openKind);
  assert.equal(labels.length, 1);
  const [label] = labels;
  assert.equal(label.name, 'Unsolved');
  assert.equal(label.cx, W / 2);
  assert.equal(row[0].cx + row.at(-1).cx, W);
  assert.ok(label.y > row[0].y + row[0].h && label.y + label.h <= H);
  assert.ok(Object.values(byId).filter(b => !b.openCode).every(b => b.y + b.h < row[0].y));
  let right = 0;
  for (const { id, code } of questions) {
    const box = byId[id];
    assert.equal(box.openKind, 'op');
    assert.equal(box.y, row[0].y);
    assert.equal(box.openCode, code);
    assert.ok(box.x - right >= G.PAD, 'clearance before ' + id);
    right = box.x + box.w;
  }
});

test('regeneration preserves both lists, math prerequisites and named follow-ups', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'tasks', 'formal', 'registry', 'inputs'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_TASKS: tasks, MAP_NODES: nodes, MAP_LINKS: links } = ctx.window;
  const model = require('../model').build({ nodes, links, layout: require('../layout') });
  const text = fs.readFileSync(path.join(__dirname, '../../todo.txt'), 'utf8');
  assert.equal(orderSolved(text, tasks, model), text);
  for (const name of ['Critical Path', 'Solved', 'Solved Pure']) {
    const rows = tasks.filter(t => t.section === name);
    for (const [i, t] of rows.entries()) for (const later of rows.slice(i + 1)) {
      if (name !== 'Solved')
        assert.ok(!model.info[t.parent].ancestors.has(later.parent), later.parent + ' should precede ' + t.parent);
      if (t.proofId && t.parent === later.parent) assert.ok(later.proofId, t.proofId);
    }
  }
});

test('physics tasks keep their own order independently of the original map results', () => {
  const nodes = ['extra', 'result', 'base'].map(id => ({id, k: 'pr'}));
  const qs = [
    {id: 'q', k: 'op', target: 'visibility', t: 'Q', related: ['base', 'result']},
    {id: 'r', k: 'op', target: 'manyCopyNonlocality', t: 'R', related: ['result']}
  ];
  const info = {
    base: {ancestors: new Set(), descendants: new Set(['middle', 'result'])},
    result: {ancestors: new Set(['base', 'middle']), descendants: new Set()},
    extra: {ancestors: new Set(), descendants: new Set()}
  };
  const model = {info, byId: Object.fromEntries(qs.map(q => [q.id, q]))};
  const text = ['ASSUMPTIONS', 'SOLVED', 'extra', '  Extra.', 'result', '  Result.',
    'base', '  - First', '    claim.', '  - Second.', 'UNSOLVED', 'q', '  Q?', 'r', '  R?'].join('\n');
  const parse = t => readTasks(t, [...nodes, ...qs]);
  const ordered = orderSolved(text, parse(text), model);
  assert.equal(ordered, text);
  const rows = parse(ordered);
  assert.deepEqual(rows.map(t => t.parent), ['extra', 'result', 'base', 'q', 'r']);
  assert.deepEqual(rows[2].statements, ['First claim.', 'Second.']);
  assert.equal(todoCounts(text, nodes).critical, 0);
});

test('a named task still follows the task on the same result in either solved section', () => {
  const parent = 'charge-quantization-from-anomalies';
  const nodes = [{ id: parent, k: 'pr' }];
  const model = { info: { [parent]: { ancestors: new Set() } } };
  const extra = 'majorana-charge-quantization\n  Follow-up.';
  const base = parent + '\n  Original task.';
  for (const subject of ['MATH', 'PHYSICS']) {
    const text = [subject + ' SOLVED', extra, base, subject + ' UNSOLVED',
      ...(subject === 'MATH' ? ['PHYSICS SOLVED', 'PHYSICS UNSOLVED'] : [])].join('\n');
    const ordered = orderSolved(text, readTasks(text, nodes), model);
    assert.equal(ordered, text.replace(extra + '\n' + base, base + '\n' + extra));
  }
});

test('the theorem index loads only on demand, shares a request and respects navigation and retry', () => {
  const fields = {}, scripts = [];
  const page = { dataset: { src: 'map/catalogue-data.js?rev=abc' },
    querySelector: key => fields[key] ??= { addEventListener() {} } };
  const ctx = vm.createContext({ window: { MAP_TASKS: [], MapIds: require('../ids') }, document: {
    getElementById: () => page, head: { append: script => scripts.push(script) },
    createElement: () => ({ remove() {} })
  } });
  loadCatalogue(ctx);
  const byId = { a: { code: 'M1', t: 'First' }, b: { code: 'P1', t: 'Second' } };
  const { catalogue } = ctx.window.createCatalogue({ byId, esc: String });
  assert.equal(scripts.length, 0);
  catalogue('theorems', 'a');
  catalogue('theorems', 'b');
  assert.equal(scripts.length, 1);
  assert.equal(scripts[0].src, page.dataset.src);
  scripts[0].onerror();
  assert.match(page.innerHTML, /Try again/);
  fields.button.onclick();
  assert.equal(scripts.length, 2);
  catalogue('proofs', '');
  ctx.window.MAP_THEOREMS = [['math/Test:one', 1, 0, ['a']], ['physics/Test:two', 2, 0, ['b']]];
  ctx.window.MAP_THEOREM_AUDIT = { snapshot: 'abc123' };
  scripts[1].onload();
  assert.match(page.innerHTML, /No proof tasks/);
  catalogue('theorems', 'b');
  assert.match(fields['.entries'].innerHTML,
    /<li><a href="https:\/\/github\.com\/kuprel\/physics-lean\/blob\/abc123\/lean\/physics\/Test\.lean#L2"[^>]*>physics\/Test:two<\/a>/);
  assert.ok(fields['.entries'].innerHTML.includes('href="info/essay.html#lean/physics%2FTest%3Atwo"'));
  assert.doesNotMatch(fields['.entries'].innerHTML, /math\/Test:one/);
  assert.equal(scripts.length, 2);
});

test('theorem rows look alike while browsing and show a title only to explain a search match', () => {
  const fields = {};
  const page = { querySelector: key => fields[key] ??= { addEventListener(type, fn) { this[type] = fn; } } };
  const ids = require('../ids');
  const [ref, title] = ids.archived['adm-mass'];
  const ctx = vm.createContext({ window: { MAP_TASKS: [], MapIds: ids,
    MAP_THEOREMS: [[ref, 1, -1, []], ['math/Test:one', 2, 0, ['a']], ['math/Test:two', 3, -1, []]] },
    document: { getElementById: () => page }, history: { replaceState() {} } });
  loadCatalogue(ctx);
  const byId = { a: { id: 'a', code: 'M1', t: 'First result', mainProof: 'math/Test:one' } };
  ctx.window.createCatalogue({ byId, esc: String }).catalogue('theorems', '');
  const results = () => fields['.entries'].innerHTML;
  assert.equal(results().match(/<li>/g).length, 3);
  assert.doesNotMatch(results(), /<strong>/);
  fields.input.value = title;
  fields.input.input();
  assert.equal(results().match(/<li>/g).length, 1);
  assert.ok(results().includes(`<strong>${title}</strong>${ref}`));
  fields.input.value = '';
  fields.input.input();
  assert.doesNotMatch(results(), /<strong>/);
});

test('each proof section has one ordered list and retains task ranks in searches', () => {
  const fields = {};
  const page = { querySelector: key => fields[key] ??= { addEventListener(type, fn) { this[type] = fn; } } };
  const tasks = ['a', 'b', 'a'].map((parent, i) =>
    ({ section: 'Solved', parent, text: 'Task ' + i, line: i + 1 }));
  Object.assign(tasks[0], { target: 'jointRecords', targetFile: 'lean/math/UnsolvedTargets.lean', targetLine: 26 });
  tasks.unshift({ section: 'Critical Path', parent: 'a', text: 'Prerequisite', line: 20 });
  const ctx = vm.createContext({ window: { MAP_TASKS: tasks, MapIds: require('../ids') },
    document: { getElementById: () => page }, history: { replaceState() {} } });
  loadCatalogue(ctx);
  const byId = { a: { t: 'First' }, b: { t: 'Second' } };
  ctx.window.createCatalogue({ byId, esc: String }).catalogue('proofs', 'solved');
  const results = () => fields['.entries'].innerHTML;
  const ranks = () => [...results().matchAll(/<li value="(\d+)">.*?todo\.txt#L(\d+)"/g)].map(m => m.slice(1));
  assert.doesNotMatch(page.innerHTML, /All subjects|class="category"/);
  assert.doesNotMatch(results(), /<h4>/);
  assert.ok(results().includes('href="info/essay.html#lean/math%2FUnsolvedTargets%3AUnsolvedTargets.jointRecords"'));
  assert.deepEqual(ranks(), [['1', '1'], ['2', '2'], ['3', '3']]);
  fields.input.value = '@a';
  fields.input.input();
  assert.deepEqual(ranks(), [['1', '1'], ['3', '3']]);
  fields.select.value = 'Critical Path';
  fields.select.change();
  assert.deepEqual(ranks(), [['1', '20']]);
});

test('each question opens its exact TODO text from its box and its related results', () => {
  const ctx = vm.createContext({ window: {}, document: { getElementById: () => null } });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'tasks', 'ids'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  loadCatalogue(ctx);
  const byId = Object.fromEntries(ctx.window.MAP_NODES.map(n => [n.id, n]));
  const catalogue = ctx.window.createCatalogue({ byId });
  for (const q of catalogue.questions) {
    assert.equal(byId[q.id].x, q.text);
    assert.equal(byId[q.id].target, q.target);
    assert.equal(catalogue.questionCount(q.id), 0);
    for (const id of byId[q.id].related) {
      assert.ok(catalogue.related.get(id).includes(q.id));
      assert.ok(catalogue.tasksFor(id).includes(q));
    }
  }
});

test('a shared ID renders once and each filter shows its own tasks', () => {
  const fields = {};
  const page = { querySelector: key => fields[key] ??= { addEventListener(type, fn) { this[type] = fn; } } };
  const tasks = [{ section: 'Critical Path', parent: 'bell', text: 'Prerequisite', line: 1,
    other: { text: 'Extension' } }];
  const ctx = vm.createContext({ window: { MAP_TASKS: tasks, MapIds: require('../ids') },
    document: { getElementById: () => page }, history: { replaceState() {} } });
  loadCatalogue(ctx);
  const catalogue = ctx.window.createCatalogue({ byId: {bell: {t: 'Bell'}}, esc: String });
  const results = () => fields['.entries'].innerHTML;
  catalogue.catalogue('proofs', '');
  assert.equal(results().match(/href="#bell"/g).length, 1);
  assert.match(results(), /Prerequisite.*Extension/);
  fields.input.value = 'Extension';
  fields.input.input();
  assert.match(results(), /Extension/);
  catalogue.catalogue('proofs', 'critical');
  assert.match(results(), /Prerequisite/);
  assert.doesNotMatch(results(), /Extension/);
  catalogue.catalogue('proofs', 'other');
  assert.match(results(), /Extension/);
  assert.doesNotMatch(results(), /Prerequisite/);
});
