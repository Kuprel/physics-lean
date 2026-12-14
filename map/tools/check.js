#!/usr/bin/env node
/* Checks the proof map's data against the Lean sources and writes formal.js.
   Run tools/leanindex.py first. Usage: node tools/check.js */
const fs = require('fs'), path = require('path'), vm = require('vm');
const dir = path.join(__dirname, '..');
const ctx = { window: {} }; ctx.globalThis = ctx; vm.createContext(ctx);
for (const f of ['data-1.js', 'data-2.js', 'data-3.js', 'data-4.js']) vm.runInContext(fs.readFileSync(path.join(dir, f), 'utf8'), ctx);
const Layout = require(path.join(dir, 'layout.js'));
const nodes = ctx.window.MAP_NODES;
const decls = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json'), 'utf8'));
let problems = 0;
const bad = m => { problems++; console.log('PROBLEM  ' + m); };

/* 1. ids and dependencies */
const byId = {};
for (const n of nodes) {
  if (byId[n.id]) bad('duplicate id ' + n.id);
  if (!/^[A-Za-z0-9-]+$/.test(n.id)) bad('id not hash safe: ' + n.id);
  if (!['ax', 'pr', 'as', 'ci', 'op'].includes(n.k)) bad('kind of ' + n.id);
  byId[n.id] = n;
}
const L = Layout.compute(nodes);
for (const e of L.edges) {
  if (!byId[e.from]) { bad('unknown dependency ' + e.from + ' of ' + e.to); continue; }
  if (byId[e.from].r >= byId[e.to].r) bad('edge does not go down: ' + e.from + ' > ' + e.to);
  if (e.words && !['ax', 'as'].includes(byId[e.from].k)) bad('~ on a box that is not an axiom or assumption: ' + e.from + ' > ' + e.to);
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

/* 5. joins the machine checked: the later box's theorems call the earlier box's theorems */
const closureCache = {};
function closure(ref) {
  if (closureCache[ref]) return closureCache[ref];
  const seen = new Set(), stack = [ref];
  while (stack.length) {
    const k = stack.pop();
    if (seen.has(k)) continue;
    seen.add(k);
    for (const u of (decls[k] || { uses: [] }).uses) stack.push(u);
  }
  return (closureCache[ref] = seen);
}
const isThm = ref => decls[ref] && ['theorem', 'lemma'].includes(decls[ref].kind);
const formal = [], inWords = [];
for (const e of L.edges) {
  const a = byId[e.from], b = byId[e.to];
  if (!a || a.k !== 'pr' || b.k !== 'pr') continue;
  const own = new Set((a.lean || []).filter(isThm));
  let via = null;
  for (const ref of b.lean || []) {
    for (const u of closure(ref)) if (u !== ref && own.has(u)) { via = ref + ' uses ' + u; break; }
    if (via) break;
  }
  (via ? formal : inWords).push(e.from + '>' + e.to + (via ? '   [' + via + ']' : ''));
}
const allMods = new Set(Object.keys(decls).map(k => k.split(':')[0]));
const totals = {files: allMods.size, theorems: Object.keys(decls).filter(isThm).length};
if (!problems) fs.writeFileSync(path.join(dir, 'formal.js'),
  '/* Written by tools/check.js from the Lean sources. Joins between two checked boxes in which the\n' +
  '   later proof calls a theorem of the earlier box. */\n' +
  'window.MAP_LEAN = ' + JSON.stringify(totals) + ';\n' +
  'window.MAP_FORMAL = ' + JSON.stringify(formal.map(s => s.split('   ')[0]), null, 0) + ';\n');

/* 6. report */
const count = {}; nodes.forEach(n => { count[n.k] = (count[n.k] || 0) + 1; });
const refs = new Set(); nodes.forEach(n => (n.lean || []).forEach(r => refs.add(r)));
const mods = new Set([...refs].map(r => r.split(':')[0]));
console.log('boxes', nodes.length, JSON.stringify(count), ' arrows', L.edges.length, ' bends', bends);
console.log('canvas', L.W + ' x ' + L.H);
console.log('Lean names used', refs.size, 'from', mods.size, 'files; files never named:', [...allMods].filter(m => !mods.has(m)).join(', ') || 'none');
console.log('joins checked by machine (' + formal.length + '):'); formal.forEach(s => console.log('   ' + s));
console.log('joins in words between checked boxes (' + inWords.length + '): ' + inWords.join('  '));
console.log(problems ? problems + ' problems' : 'no problems');
process.exit(problems ? 1 : 0);
