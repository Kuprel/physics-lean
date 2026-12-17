#!/usr/bin/env node
// Reproduce the dependency evidence for lean/BLUE_NODES.md, without writing site files.
// A newer index may also contain additional modules.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { execFileSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const repo = path.resolve(__dirname, '../..');
const ref = 'f03cadf6e435b3d0991b99f92ef164c84a1c885a';
const git = (...args) => execFileSync('git', args, { cwd: repo, maxBuffer: 64 << 20 });
const read = file => git('show', ref + ':' + file).toString();
const hash = (algo, b) => createHash(algo).update(b).digest('hex');
const { sources, declarations } = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json')));

// Restrict the graph to the original imports before looking for callers.
// Require the audited module sources and indexing tools to match byte for byte.
const imports = new Set([...read('lean/FromAxioms.lean').matchAll(/^import FromAxioms\.(\w+)$/gm)].map(m => m[1]));
const ds = Object.fromEntries(Object.entries(declarations).filter(([ref]) => imports.has(ref.split(':')[0])));
// Reproduce the four bundles recognized by leanindex.py at f03cadf.
// Later reviews can shorten paths. Keep them for the current comparison.
const originalBundles = new Set(['TestExtension:Subspaces', 'MeasurementMixtures:Before',
  'MeasurementMixtures:Faces', 'MeasurementMixtures:Wiring']);
for (const [name, d] of Object.entries(ds)) {
  if (d.components && !originalBundles.has(name)) {
    const { components, ...original } = d;
    ds[name] = original;
  }
}
const blobs = new Map(git('ls-tree', '-r', ref, 'lean').toString().trim().split('\n').map(line => {
  const [mode, file] = line.split('\t');
  return [file, mode.split(' ')[2]];
}));
for (const file of ['MapIndex.lean', 'lean-toolchain', 'lake-manifest.json',
  ...[...imports].map(mod => 'FromAxioms/' + mod + '.lean')]) {
  const name = 'lean/' + file, b = fs.readFileSync(path.join(repo, name));
  assert.equal(hash('sha256', b), sources[file], 'stale index for ' + name);
  assert.equal(hash('sha1', Buffer.concat([Buffer.from('blob ' + b.length + '\0'), b])),
    blobs.get(name), 'different source revision for ' + name);
}
assert.deepEqual(new Set(Object.keys(ds).map(ref => ref.split(':')[0])), imports);
const ctx = vm.createContext({ window: {} });
for (const f of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data', 'layout', 'model', 'tools/axioms']) {
  if (f === 'tools/axioms') ctx.module = { exports: {} };
  vm.runInContext(read('map/' + f + '.js'), ctx, { filename: f });
}
const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: status, MapLayout: layout, MapModel } = ctx.window;
const { info, results, counts } = MapModel.build({ nodes, links, layout, status });
const { proofInputs, premisePath } = ctx.module.exports;
const trace = proofInputs(nodes, ds);
const theorem = r => ['theorem', 'lemma'].includes(ds[r].kind);
const axioms = nodes.filter(n => n.k === 'ax').map(n => [n.id, n.lean.filter(r => !theorem(r))]);
const predicates = new Set(axioms.flatMap(([, refs]) => refs));
const reverse = new Map();
for (const [r, d] of Object.entries(ds)) for (const dep of d.uses) {
  if (!reverse.has(dep)) reverse.set(dep, []);
  reverse.get(dep).push(r);
}
function closure(roots, fields) {
  const seen = new Set(roots);
  for (const r of seen) for (const f of fields) for (const dep of ds[r][f]) seen.add(dep);
  return seen;
}
// A caller is evidence of an application, never an input of the theorem it calls.
// Take one shortest path per caller. The caller must itself mention a mapped premise.
function applications(roots) {
  const queue = new Map(roots.map(r => [r, [r]])), found = [];
  for (const [r, chain] of queue) {
    if (theorem(r)) {
      const matches = axioms.map(([id, refs]) => [id, premisePath(ds, r, refs)]).filter(([, p]) => p);
      if (matches.length) found.push({ chain, matches });
    }
    for (const u of reverse.get(r) || []) if (!queue.has(u)) queue.set(u, [...chain, u]);
  }
  return found;
}
const rows = [], all = new Set();
for (const n of results) {
  const i = info[n.id], paths = trace(n);
  assert.deepEqual(JSON.parse(JSON.stringify(paths)), JSON.parse(JSON.stringify(i.axiomPaths)), n.id);
  if (i.strict) continue;
  const roots = (n.mainProof ? [n.mainProof] : n.lean).filter(theorem);
  assert(roots.length && !i.hasFoundation && !i.debts.length && !i.someRoutes.length, n.id);
  const proof = closure(roots, ['uses']);
  for (const r of proof) all.add(r);
  // Broader than a proof path. Test for overlooked references, never award credit for them.
  const wide = closure(roots, ['uses', 'hyps', 'stmt']);
  assert(![...wide].some(r => predicates.has(r)), 'review reference in ' + n.id);
  const greenParents = n.d.filter(id => info[id].strict).map(id => ({
    id, path: links[id + '>' + n.id].path, axiomPaths: info[id].axiomPaths
  }));
  rows.push({ id: n.id, title: n.t, roots, proofSize: proof.size, broadSize: wide.size,
    greenParents, applications: applications(roots) });
}
const summary = { ref, results: counts.results, green: counts.strict, blue: rows.length,
  selected: new Set(rows.flatMap(r => r.roots)).size, reachable: all.size,
  withGreenParent: rows.filter(r => r.greenParents.length).length,
  withApplication: rows.filter(r => r.applications.length).length };
// Check the human review against the audited nodes and the exact declaration locations.
// A candidate must cite a separate theorem with a real path to a numbered predicate.
function checkReview() {
  const md = fs.readFileSync(path.join(repo, 'lean/BLUE_NODES.md'), 'utf8');
  const locations = new Map(Object.keys(ds).filter(theorem).map(r =>
    [r.split(':')[0] + '.lean#L' + ds[r].line, r]));
  const counts = {};
  for (const section of ['Candidate connections', 'Physical inputs', 'Model results']) {
    const table = md.split('## ' + section + '\n')[1].split('\n## ')[0];
    counts[section] = 0;
    for (const line of table.split('\n').filter(l => /^\| \d/.test(l))) {
      const [, num, result, count, note] = line.split('|').map(s => s.trim());
      const row = rows[Number(num) - 1];
      assert(!row.review && result.includes('/#' + row.id + ')'), result);
      assert.equal(Number(count), row.roots.length, row.id);
      const refs = [...line.matchAll(/\(FromAxioms\/(\w+\.lean#L\d+)\)/g)].map(m => locations.get(m[1]));
      const [example, ...related] = refs;
      assert(row.roots.includes(example) && refs.every(Boolean), row.id);
      const candidates = related.map(r => ({ ref: r, paths: trace({ mainProof: r }) }))
        .filter(e => Object.keys(e.paths).length);
      if (section === 'Candidate connections') assert(candidates.length, row.id);
      row.review = { section, example, note, candidates };
      counts[section]++;
    }
  }
  assert(rows.every(r => r.review), 'incomplete node review');
  return counts;
}
function compare() {
  const current = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data']) {
    const src = fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8');
    vm.runInContext(src, current);
  }
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: status } = current.window;
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const find = require('./axioms').proofInputs(nodes, declarations);
  const changed = [];
  for (const n of graph.results) {
    const paths = find(n);
    assert.deepEqual(paths, JSON.parse(JSON.stringify(graph.info[n.id].axiomPaths)), n.id);
    const old = info[n.id];
    if (!old || old.strict === graph.info[n.id].strict) continue;
    const color = { standard: 'green', strict: 'blue', pr: 'gray' }[graph.info[n.id].proofStatus];
    changed.push({ id: n.id, color, mainProof: n.mainProof, paths });
  }
  return { green: graph.counts.standard, blue: graph.counts.numbered, gray: graph.counts.other, changed };
}
if (require.main === module) {
  summary.review = checkReview();
  if (process.argv.includes('--compare')) {
    const current = compare();
    if (process.argv.includes('--json')) console.log(JSON.stringify({ summary, current }, null, 2));
    else {
      console.log('Current results', current.green, 'green,', current.blue, 'blue,', current.gray, 'gray');
      for (const row of current.changed) {
        console.log(row.id, row.color);
        for (const path of Object.values(row.paths)) console.log('  ' + path.join(' → '));
      }
    }
  }
  else if (process.argv.includes('--json')) console.log(JSON.stringify({ summary, rows }, null, 2));
  else console.log(summary);
}
module.exports = { ref, rows, summary, ds, checkReview };
