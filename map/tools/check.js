#!/usr/bin/env node
/* Checks the proof map's data against the Lean sources and writes formal.js.
   Run tools/leanindex.py first. Usage: node tools/check.js */
const fs = require('fs'), path = require('path'), vm = require('vm');
const dir = path.join(__dirname, '..');
const ctx = { window: {} }; ctx.globalThis = ctx; vm.createContext(ctx);
for (const f of ['data-1.js', 'data-2.js', 'data-3.js', 'data-4.js']) vm.runInContext(fs.readFileSync(path.join(dir, f), 'utf8'), ctx);
const Layout = require(path.join(dir, 'layout.js'));
const nodes = ctx.window.MAP_NODES;
const {sources, declarations: decls} = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json'), 'utf8'));
const crypto = require('crypto');
if (!sources || !decls || !Object.entries(sources).every(([file, sha]) => {
  const src = path.join(dir, '..', 'lean', file);
  return fs.existsSync(src) && crypto.createHash('sha256').update(fs.readFileSync(src)).digest('hex') === sha;
})) {
  console.error('The Lean proof index is stale. Run python3 map/tools/leanindex.py first.');
  process.exit(1);
}
let problems = 0;
const bad = m => { problems++; console.log('PROBLEM  ' + m); };

/* 1. ids and dependencies */
const byId = {};
for (const n of nodes) {
  if (byId[n.id]) bad('duplicate id ' + n.id);
  if (!/^[A-Za-z0-9-]+$/.test(n.id)) bad('id not hash safe: ' + n.id);
  if (!['setting', 'ax', 'pr', 'as', 'ci', 'op'].includes(n.k)) bad('kind of ' + n.id);
  byId[n.id] = n;
}
const axioms = nodes.filter(n => n.k === 'ax').map(n => n.id).sort();
if (axioms.join(' ') !== 'A1 A2 A3 A4 A5 S1 S2 S3 S4') bad('unexpected axioms: ' + axioms.join(' '));
if (byId.setting?.k !== 'setting' || nodes.filter(n => n.k === 'setting').length !== 1)
  bad('expected one setting separate from the nine axioms');
const L = Layout.compute(nodes);
for (const e of L.edges) {
  if (!byId[e.from]) { bad('unknown dependency ' + e.from + ' of ' + e.to); continue; }
  if (byId[e.from].r >= byId[e.to].r) bad('edge does not go down: ' + e.from + ' > ' + e.to);
  if (e.words && !['setting', 'ax', 'as'].includes(byId[e.from].k)) bad('~ on a box other than the setting, an axiom or an assumption: ' + e.from + ' > ' + e.to);
}

/* 2. every Lean name exists, and only checked boxes carry names */
for (const n of nodes) {
  if (n.k !== 'pr' && n.lean) bad(n.id + ' is not a checked box but lists Lean names');
  if (n.k === 'pr' && !(n.lean && n.lean.length)) bad(n.id + ' is a checked box without Lean names');
  for (const ref of n.lean || []) {
    const d = decls[ref];
    if (!d) bad('no such Lean declaration: ' + ref + ' (in ' + n.id + ')');
  }
}

/* 3. text rules */
for (const n of nodes) for (const key of ['l', 't', 's', 'x', 'g']) {
  const v = n[key]; if (!v) continue;
  if (/[–—]/.test(v)) bad('long dash in ' + n.id + '.' + key);
  if (key === 'l') for (const line of v.split('|')) {
    const wpx = line.length * 6.5;
    if (!n.span && wpx > L.G.NODEW - 12) bad('label line too wide in ' + n.id + ': "' + line + '" (' + line.length + ' chars)');
  }
  if (key === 'l' && v.split('|').length > 3) bad('more than three label lines in ' + n.id);
}

/* 4. geometry: boxes apart, routes clear of boxes */
for (const r in L.rows) {
  const row = L.rows[r];
  for (let i = 1; i < row.length; i++) {
    if (row[i].x < row[i - 1].x + row[i - 1].w + 8) bad('boxes too close in row ' + r + ': ' + row[i - 1].id + ' and ' + row[i].id);
  }
}
let bends = 0;
for (const e of L.edges) {
  const skip = {}; skip[e.from] = 1; skip[e.to] = 1;
  for (let i = 1; i < e.pts.length; i++) {
    if (!L.curveClear(e.pts[i - 1], e.pts[i], { rows: L.rows }, skip)) bad('route crosses a box: ' + e.from + ' > ' + e.to);
  }
  bends += e.pts.length - 2;
}

/* 5. Audit every arrow. A checked dependency needs a concrete proof path.
   A reference shared by both boxes is insufficient. Ignore definitions as
   endpoints, but follow their bodies and private helpers between theorems. */
const isThm = ref => decls[ref] && ['theorem', 'lemma'].includes(decls[ref].kind);
function proofPath(a, b) {
  const targets = new Set(a.lean.filter(isThm));
  const queue = b.lean.filter(isThm).map(ref => [ref]), seen = new Set();
  for (let i = 0; i < queue.length; i++) {
    const path = queue[i], ref = path[path.length - 1];
    if (path.length > 1 && targets.has(ref)) return path;
    if (seen.has(ref)) continue;
    seen.add(ref);
    for (const dep of decls[ref].uses) if (!seen.has(dep)) queue.push(path.concat(dep));
  }
  return null;
}
function classify(a, b, e) {
  if (a.k === 'op' || b.k === 'op') return {kind: 'open'};
  if (a.k === 'ci' || b.k === 'ci') return {kind: 'cited'};
  if (e.words) return {kind: 'context'};
  if (a.k !== 'pr' || b.k !== 'pr') return {kind: 'premise'};
  const path = proofPath(a, b);
  return path ? {kind: 'proof', path} : {kind: 'missing'};
}
const links = {}, byKind = {};
for (const e of L.edges) {
  const a = byId[e.from], b = byId[e.to], key = e.from + '>' + e.to;
  if (!a || !b) continue;
  if (links[key]) bad('duplicate arrow: ' + key);
  const link = links[key] = classify(a, b, e);
  (byKind[link.kind] ||= []).push(key);
}
if (Object.keys(links).length !== L.edges.length) bad('incomplete edge audit');
const allMods = new Set(Object.keys(decls).map(k => k.split(':')[0]));
const totals = {files: allMods.size, theorems: Object.keys(decls).filter(isThm).length};
if (!problems) fs.writeFileSync(path.join(dir, 'formal.js'),
  '/* Generated by map/tools/check.js. Proof paths run from caller to dependency. */\n' +
  'window.MAP_LEAN = ' + JSON.stringify(totals) + ';\n' +
  'window.MAP_LINKS = {\n' + Object.entries(links).map(([k, v]) =>
    '  ' + JSON.stringify(k) + ': ' + JSON.stringify(v)).join(',\n') + '\n};\n');

/* 6. Report coverage separately from errors in the data. */
const count = {}; nodes.forEach(n => { count[n.k] = (count[n.k] || 0) + 1; });
const refs = new Set(nodes.flatMap(n => n.lean || []));
const mods = new Set([...refs].map(r => r.split(':')[0]));
console.log('boxes', nodes.length, JSON.stringify(count), ' arrows', L.edges.length, ' bends', bends);
console.log('canvas', L.W + ' x ' + L.H);
console.log('Lean names used', refs.size, 'from', mods.size, 'files; files never named:', [...allMods].filter(m => !mods.has(m)).join(', ') || 'none');
console.log('arrows by evidence', Object.fromEntries(Object.entries(byKind).map(([k, v]) => [k, v.length])));
for (const [k, v] of Object.entries(links))
  console.log(v.kind, k, v.path ? v.path.join(' -> ') : '');
if (process.argv.includes('--strict') && byKind.missing?.length)
  bad(byKind.missing.length + ' arrows between checked boxes still lack a Lean proof path');
console.log(problems ? problems + ' problems' : 'no problems');
process.exit(problems ? 1 : 0);
