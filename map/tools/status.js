#!/usr/bin/env node
// Publish the searchable foundation and the dependency ledger from one
// checked build. The TODO queue is an input. Its order is never rewritten.
const fs = require('node:fs'), path = require('node:path');
const { createHash } = require('node:crypto');
const { dir, publish, loadMap } = require('./registry');
const { readTasks, theoremIndex } = require('./catalogue');
const { readLeanIndex, theoremAudit, proofGraph } = require('./theorem-audit');

const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: previous, MAP_LEAN: totals } =
  loadMap('formal', 'status-data');
const { declarations: decls, snapshot, checked } = readLeanIndex();
if (JSON.stringify(proofGraph(nodes, decls)) !== JSON.stringify(links) ||
    snapshot !== totals.snapshot || checked !== totals.checked) throw Error('Regenerate map/formal.js');
const todo = fs.readFileSync(path.join(dir, '../todo.txt'), 'utf8');
const tasks = readTasks(todo, nodes);
const index = theoremIndex(nodes, decls);
const { results, ...audit } = theoremAudit(nodes, decls, index, snapshot);
// Conditions have source links in the complete catalogue only.
audit.conditions = {};
for (const row of fs.readFileSync(path.join(dir, '../lean/results.tsv'), 'utf8').split(/\r?\n/)) {
  const [tag, name, file, title] = row.split('\t');
  if (!/^E\d+$/.test(tag)) continue;
  const ref = file.slice(0, -5) + ':' + name;
  audit.conditions[tag] = { title, ref, file, line: decls[ref].line };
}
const leanAxioms = {}, constants = {}, axiomPaths = {};
for (const [id, { proof, inputs }] of Object.entries(results)) {
  const ids = inputs.map(code => code.toLowerCase());
  leanAxioms[id] = ids.filter(k => k.startsWith('a'));
  constants[id] = ids.filter(k => k.startsWith('c'));
  if (ids.length) axiomPaths[id] = Object.fromEntries(inputs.map(tag =>
    [tag.toLowerCase(), decls[proof].paths[tag]]));
}

// Distance zero means a selected proof. Positive distances count references
// from any displayed declaration, through either types or bodies.
const used = new Set(index.filter(row => row[2] >= 0).map(row => row[0]));
const modules = {};
for (const [ref, d] of Object.entries(decls)) {
  const mod = ref.split(':')[0];
  const m = modules[mod] ??= { module: mod, theorems: 0, used: 0, defs: 0, boxes: [] };
  if (d.logicalAxioms) {
    m.theorems++;
    if (used.has(ref)) m.used++;
  } else m.defs++;
}
for (const n of nodes) for (const ref of n.lean || []) modules[ref.split(':')[0]].boxes.push(n.id);
for (const m of Object.values(modules)) {
  const text = fs.readFileSync(path.join(dir, '../lean', m.module + '.lean'), 'utf8');
  m.lines = text.trimEnd().split('\n').length;
}
if (index.length !== totals.theorems || Object.keys(modules).length !== totals.files ||
    index.filter(row => row[2] === 0).length !== Object.keys(results).length)
  throw Error('The map and the theorem catalogue are from different builds');

const count = name => tasks.filter(t => t.section === name).length;
const questions = tasks.filter(t => t.id).length;
const metrics = {
  files: totals.files, theorems: index.length, boxes: nodes.length, checked: Object.keys(results).length,
  arrows: Object.keys(links).length, proofArrows: Object.values(links).filter(l => l.kind === 'proof').length,
  missingArrows: 0, todoOpen: tasks.length, todoDone: 0, todoProofs: tasks.length - questions,
  todoUnsolved: questions, todoCritical: count('Critical Path'), todoOtherSolved: count('Solved') + count('Solved Pure'),
  todoAssumptions: count('Assumptions'), todoSolvedPure: count('Solved Pure'), todoUnsolvedPure: count('Unsolved Pure')
};
// Preserve the measured history. Record a new point for a new proof snapshot
// or changed totals, without recounting historical Lean code by regular expression.
const history = [...previous.history], last = history.at(-1);
const same = previous.proofAudit?.snapshot === snapshot && Object.keys(metrics).every(k => last?.[k] === metrics[k]);
const generated = same ? previous.generated : new Date().toISOString();
if (!same) {
  if (last?.sha === 'working tree') history.pop();
  history.push({ date: generated, sha: snapshot?.slice(0, 7) || 'working tree', ...metrics });
}
// The map dates the result's first appearance. Renaming its Lean theorem
// or changing the proof does not add a new result to the map.
const firstChecked = {};
for (const id of Object.keys(results)) {
  const first = previous.firstChecked?.[id];
  // When replacing a working-tree point, keep its additions on that same point.
  firstChecked[id] = !first || (last?.sha === 'working tree' && first === last.date) ? generated : first;
}
const status = { generated, history, firstChecked, leanAxioms, constants, axiomPaths,
  assumptionIds: tasks.filter(t => t.section === 'Assumptions').map(t => t.parent),
  modules: Object.values(modules).sort((p, q) => q.theorems - p.theorems),
  proofAudit: { standard: audit.standard, snapshot, results } };
const rows = items => '[\n' + items.map(item => '  ' + JSON.stringify(item)).join(',\n') + '\n];\n';
publish('tasks.js', '/* Generated by map/tools/status.js from todo.txt and the Lean targets. */\n' +
  'window.MAP_TASKS = ' + rows(tasks));
publish('catalogue-data.js',
  '/* Generated by map/tools/status.js. Theorem rows give name, source line, distance and nearest boxes. */\n' +
  'window.MAP_THEOREMS = ' + rows(index) +
  'window.MAP_THEOREM_AUDIT = ' + JSON.stringify(audit) + ';\n');
publish('status-data.js', '/* Generated by map/tools/status.js. Do not edit. */\nwindow.MAP_STATUS = ' +
  JSON.stringify(status) + ';\n');
// Keep the registry, graph and status data in sync across cached page loads.
// Only update local assets already tagged with a ten-digit content hash.
for (const page of ['../index.html', '../status/index.html', '../info/index.html', '../info/essay.html', '../info/spheres.html']) {
  const file = path.join(dir, page);
  const html = fs.readFileSync(file, 'utf8');
  const updated = html.replace(/((?:src|href)="([\w./-]+\.(?:js|css))\?rev=)[a-f0-9]{10}"/g,
    (_, prefix, asset) => {
      const bytes = fs.readFileSync(path.resolve(path.dirname(file), asset));
      return prefix + createHash('sha256').update(bytes).digest('hex').slice(0, 10) + '"';
    });
  if (updated !== html) publish(page, updated);
}
console.log(index.length + ' named proofs, ' + used.size + ' reachable proofs, ' +
  Object.keys(results).length + ' selected results, ' + questions + ' open problems.');
