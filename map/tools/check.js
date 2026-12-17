#!/usr/bin/env node
/* Checks the proof map's data against the Lean sources and writes formal.js.
   Run tools/leanindex.py first. Usage: node tools/check.js */
const fs = require('fs'), path = require('path'), vm = require('vm');
const dir = path.join(__dirname, '..');
const ctx = { window: {} }; ctx.globalThis = ctx; vm.createContext(ctx);
for (const f of ['data-1.js', 'data-2.js', 'data-3.js', 'data-4.js', 'research.js']) vm.runInContext(fs.readFileSync(path.join(dir, f), 'utf8'), ctx);
const Layout = require(path.join(dir, 'layout.js'));
const nodes = ctx.window.MAP_NODES;
const { readTasks, checkBranches } = require('./catalogue');
vm.runInContext(fs.readFileSync(path.join(dir, 'branches.js'), 'utf8'), ctx);
checkBranches(ctx.window.MAP_BRANCHES, nodes);
const tasks = readTasks(fs.readFileSync(path.join(dir, '..', 'todo.txt'), 'utf8'), nodes);
const { declarations: decls, snapshot } = require('./theorem-audit').readLeanIndex();
const { STANDARD } = require('../model');
let problems = 0;
const bad = m => { problems++; console.log('PROBLEM  ' + m); };

/* 1. ids and dependencies */
const byId = {};
for (const n of nodes) {
  if (byId[n.id]) bad('duplicate id ' + n.id);
  if (!/^[A-Za-z0-9-]+$/.test(n.id)) bad('id not hash safe: ' + n.id);
  if (!['logic', 'ax', 'pr', 'as', 'ci', 'op'].includes(n.k)) bad('kind of ' + n.id);
  byId[n.id] = n;
}
const axioms = nodes.filter(n => n.k === 'ax');
if (nodes.filter(n => n.k === 'logic').length !== 1 || byId['lean-axioms']?.k !== 'logic' ||
    byId['lean-axioms'].d?.length) bad('expected one root for the standard Lean axioms');
if (axioms.length !== 26) bad('expected 26 source nodes');
axioms.forEach((n, i) => {
  const label = 'A' + (i + 1);
  const key = (i < 18 ? 'SourceNode:' : 'PhysicalSources:FromAxioms.SourceNode.') + label;
  if (n.lean?.[0] !== key || !n.id.startsWith(label.toLowerCase() + '-') || !n.t.startsWith(label + '. '))
    bad('incorrect Lean source for ' + n.id);
  if (n.r !== 1 + Math.floor(i / 13)) bad('incorrect source group for ' + label);
});
for (const n of nodes.filter(n => n.k === 'as')) {
  if (!tasks.some(t => t.section === 'Assumptions' && t.parent === n.id)) bad('missing task for ' + n.id);
}
for (const n of nodes) for (const dep of n.d || []) {
  if (!byId[dep.replace(/~$/, '')]) bad('unknown dependency ' + dep + ' of ' + n.id);
}
if (problems) process.exit(1);
for (const n of nodes) for (const id of n.related || []) {
  if (!byId[id] || n.id === id) bad('invalid related result ' + id + ' on ' + n.id);
}
const L = Layout.compute(nodes, tasks);
const root = L.byId['lean-axioms'];
if (root.cx !== L.W / 2 || nodes.some(n => n.k !== 'logic' && L.byId[n.id].y <= root.y + root.h))
  bad('the logical axioms must stand alone at the top');
for (const [i, n] of axioms.entries()) {
  const b = L.byId[n.id], first = L.byId[axioms[i < 13 ? 0 : 13].id];
  if (b.x !== first.x || (i % 13 && b.y <= L.byId[axioms[i - 1].id].y + b.h) ||
      (i >= 13 && b.y !== L.byId[axioms[i - 13].id].y)) bad('misaligned axiom ' + n.id);
}
for (const e of L.edges) {
  if (!byId[e.from]) { bad('unknown dependency ' + e.from + ' of ' + e.to); continue; }
  if (byId[e.from].r >= byId[e.to].r) bad('edge does not go down: ' + e.from + ' > ' + e.to);
  if (e.words && !['ax', 'as'].includes(byId[e.from].k)) bad('~ on a box other than an axiom or an assumption: ' + e.from + ' > ' + e.to);
}

/* 2. every Lean name exists. Checked boxes must name one. Axioms and assumptions may name the declaration that states them. */
for (const n of nodes) {
  if (n.k === 'pr' && !(n.lean && n.lean.length)) bad(n.id + ' is a checked box without Lean names');
  if (n.k === 'pr' && !n.lean?.some(r => ['theorem', 'lemma'].includes(decls[r]?.kind)))
    bad(n.id + ' lists no theorem');
  if (n.mainProof && (!n.lean?.includes(n.mainProof) || !['theorem', 'lemma'].includes(decls[n.mainProof]?.kind)))
    bad(n.id + ' needs a listed theorem as its main proof');
  if (new Set(n.lean || []).size !== (n.lean || []).length) bad('duplicate Lean reference in ' + n.id);
  for (const ref of n.lean || []) {
    const d = decls[ref];
    if (!d) bad('no such Lean declaration: ' + ref + ' (in ' + n.id + ')');
  }
}

for (const item of ctx.window.MAP_RECENT || []) {
  if (!byId[item.id]?.lean?.some(r => r.endsWith(':' + item.name) || r.endsWith('.' + item.name))) bad('stale recent proof ' + item.name);
}

/* 3. text rules. No long dash (U+2013 or U+2014) in any text or formula, and no '--' inside
   \text{...}, where KaTeX would set it as a long dash. */
function textArgs(v) {
  const out = [], re = /\\(?:text(?:rm|it|bf|sf|tt|normal)?|mbox)\s*\{/g;
  let m;
  while ((m = re.exec(v))) {
    let depth = 1, i = re.lastIndex;
    for (; i < v.length && depth; i++) {
      if (v[i] === '\\') { i++; continue; }
      if (v[i] === '{') depth++; else if (v[i] === '}') depth--;
    }
    out.push(v.slice(re.lastIndex, i - 1));
  }
  return out;
}
for (const n of nodes) for (const key of ['l', 'n', 't', 's', 'x', 'g', 'math', 'eq', 'srcNote']) {
  const v = n[key]; if (!v) continue;
  if (typeof v !== 'string') { bad(n.id + '.' + key + ' is not text'); continue; }
  if (/[\u2013\u2014]/.test(v)) bad('long dash in ' + n.id + '.' + key);
  for (const arg of textArgs(v)) if (arg.includes('--')) bad("'--' inside \\text in " + n.id + '.' + key + ': ' + arg);
  if (key === 'l') for (const line of v.split('|')) {
    const wpx = line.length * 6.5;
    if (!n.span && wpx > L.G.NODEW - 12) bad('label line too wide in ' + n.id + ': "' + line + '" (' + line.length + ' chars)');
  }
  if (key === 'l' && v.split('|').length > 3) bad('more than three label lines in ' + n.id);
}

/* 3a. short names. Every box but the axioms has a short name n, shown when the map is
   too far out for its label: one to three words that tell the boxes apart. A soft hyphen (U+00AD) may
   mark where a long word breaks. The map draws all names at one size, so each must fit its box (an open
   box is narrower) in one or two lines at NAME.MIN or more, or every name on a small screen goes blank.
   The width is the label measure, 6.5px a character at 12.5px, but names are set bolder and larger, so
   wide letters count more and thin ones less. The classes follow the 650-weight system font, and on every
   name the map has now this measure is at least as wide as the browser's, so a name that passes renders at
   NAME.MIN or more. */
const NAMEW = t => [...t].reduce((w, ch) => w + (/[ijlI.,:;'! ]/.test(ch) ? 0.5 : /[frt]/.test(ch) ? 0.7 : ch === '-' ? 0.85
  : /[mM]/.test(ch) ? 1.65 : ch === 'w' ? 1.5 : ch === 'W' ? 1.85 : /\p{Lu}/u.test(ch) ? 1.4 : /[0-9=+]/.test(ch) ? 1.25 : 1.1), 0) * 6.5 / 12.5;
const names = {};
for (const n of nodes) {
  if (n.k === 'ax') continue;
  if (typeof n.n !== 'string' || !n.n.trim()) { bad(n.id + ' has no short name n'); continue; }
  const flat = n.n.split('\u00AD').join('');
  if (n.n !== n.n.trim() || /\s{2}|\||\u00AD\u00AD|\u00AD[\s-]|[\s-]\u00AD|^\u00AD|\u00AD$/.test(n.n)) bad('stray space, soft hyphen or | in the short name of ' + n.id);
  if (flat.split(' ').length > 3 || flat.length > 16) bad('short name of ' + n.id + ' is longer than three words or 16 characters: ' + flat);
  const fit = Layout.nameFit(n.n, NAMEW, n.k);
  if (fit.fs < Layout.NAME.MIN) bad('short name of ' + n.id + ' fits only at ' + fit.fs.toFixed(1) + 'px, under ' + Layout.NAME.MIN + ': ' + fit.lines.join(' | '));
  if (names[flat]) bad('short name ' + flat + ' used by both ' + names[flat] + ' and ' + n.id);
  names[flat] = n.id;
}

/* 3b. publications: every reference names a work in sources.js, every work is
   cited, and each work has authors, a title, a venue, a year and a web address. */
vm.runInContext(fs.readFileSync(path.join(dir, 'sources.js'), 'utf8'), ctx);
const works = ctx.window.MAP_SOURCES || {}, citedKeys = new Set();
for (const n of nodes) {
  if (n.src !== undefined && !Array.isArray(n.src)) bad('src of ' + n.id + ' is not a list');
  for (const ref of n.src || []) {
    const key = ref.split('#')[0];
    if (!works[key]) bad('no such publication: ' + key + ' (in ' + n.id + ')');
    if (/[\u2013\u2014]/.test(ref)) bad('long dash in a reference of ' + n.id);
    citedKeys.add(key);
  }
}
for (const [key, w] of Object.entries(works)) {
  if (!/^[a-z][a-z0-9]*$/.test(key)) bad('publication key not lower case letters and digits: ' + key);
  if (!citedKeys.has(key)) bad('publication never cited: ' + key);
  for (const f of ['a', 't', 'v', 'u']) {
    if (typeof w[f] !== 'string' || !w[f].trim()) bad('publication ' + key + ' lacks ' + f);
    else if (/[\u2013\u2014]/.test(w[f])) bad('long dash in publication ' + key + '.' + f);
  }
  if (!Number.isInteger(w.y) || w.y < 1600 || w.y > 2100) bad('publication ' + key + ' has no year');
  if (typeof w.u === 'string' && !/^https:\/\/\S+$/.test(w.u)) bad('publication ' + key + ' address is not https');
}

/* 4. geometry: boxes apart, routes clear of boxes */
for (const r in L.rows) {
  const row = L.rows[r];
  for (let i = 1; i < row.length; i++) {
    if (row[i].x < row[i - 1].x + row[i - 1].w + 8) bad('boxes too close in row ' + r + ': ' + row[i - 1].id + ' and ' + row[i].id);
  }
}
const obstacles = Object.values(L.byId).concat(L.headings);
for (const h of L.headings) {
  for (const id of h.ids) if (!byId[id]) bad('unknown zoom target ' + id);
  if (obstacles.some(b => b !== h && h.y < b.y + b.h + 8 && b.y < h.y + h.h + 8 &&
      h.x < b.x + b.w + 8 && b.x < h.x + h.w + 8))
    bad('overlapping heading ' + h.name);
}
let bends = 0;
const visible = {};
for (const e of L.edges) {
  if (!e.shortcut) (visible[e.to] ||= []).push(e.from);
  const key = e.from + ' > ' + e.to;
  const a = L.byId[e.from], b = L.byId[e.to];
  const side = a.k === 'ax';
  const leavesBox = side
    ? e.sx === (a.side ? a.x : a.x + a.w) && e.sy >= a.y + 16 && e.sy <= a.y + a.h - 16
    : e.sx >= a.x && e.sx <= a.x + a.w;
  if (e.pts[0][0] !== e.sx || e.pts.at(-1)[0] !== e.tx ||
      e.pts[0][1] !== (side ? e.sy : a.y + a.h) || e.pts.at(-1)[1] !== b.y || !leavesBox ||
      e.tx < b.x + 24 || e.tx > b.x + b.w - 24) bad('arrow misses endpoint ' + key);
  const path = e.d.split('C');
  if (path[0] !== 'M' + e.pts[0] || path.length !== e.pts.length - 1) bad('invalid path ' + key);
  for (let i = 1; i < e.pts.length; i++) {
    const [x, y] = e.pts[i - 1], [u, v] = e.pts[i];
    if (![x, y, u, v].every(Number.isFinite) || x < 0 || x > L.W || y < 0 || y > L.H ||
        (side ? (x === u && y === v) : y >= v))
      bad('invalid segment ' + key);
    // A cubic lies inside the convex hull of its control points. Checking
    // the whole rectangle then proves clearance, even between sample points.
    if (i < e.pts.length - 1) {
      const curve = (path[i] || '').split(',').map(Number);
      const [x1, y1, x2, y2, endX, endY] = curve;
      if (curve.length !== 6 || !curve.every(Number.isFinite) || endX !== u || endY !== v ||
          Math.min(x1, x2) < Math.min(x, u) || Math.max(x1, x2) > Math.max(x, u) ||
          Math.min(y1, y2) < Math.min(y, v) || Math.max(y1, y2) > Math.max(y, v) ||
          (!side && y2 < y1)) bad('invalid curve ' + key);
    } else if (x !== u) bad('tilted arrowhead ' + key);
    for (const o of obstacles) {
      if (o.id === e.from || o.id === e.to) continue;
      if (Math.min(x, u) < o.x + o.w + 9 && Math.max(x, u) > o.x - 9 &&
          Math.min(y, v) < o.y + o.h + 9 && Math.max(y, v) > o.y - 9) bad('route crosses ' + o.id + ' on ' + key);
    }
  }
  bends += e.pts.length - 2;
}
for (const e of L.edges.filter(e => e.shortcut)) {
  const seen = new Set([e.to]);
  for (const id of seen) for (const parent of visible[id] || []) seen.add(parent);
  if (!seen.has(e.from)) bad('overview disconnects ' + e.from + ' > ' + e.to);
}

/* 5. Audit every arrow. A checked dependency needs a concrete proof path.
   A reference shared by both boxes is insufficient. Ignore definitions as
   endpoints, but follow their bodies and private helpers between theorems. */
const { isThm, proofPath, premiseCheck, providesPremise } = require('./evidence.js');
for (const n of nodes) if (n.provides && !providesPremise(n))
  bad(n.id + ' lacks a checked conclusion for ' + n.provides);
function classify(a, b, e) {
  if (a.k === 'op' || b.k === 'op') return {kind: 'open'};
  // The root stands for Lean's logical axioms, not a declaration called
  // by the proof. Check each listed theorem, including constructive proofs.
  if (a.k === 'logic') {
    const callers = (b.lean || []).filter(isThm);
    if (b.k !== 'pr' || !callers.length) bad('expected a proved result below ' + a.id);
    const used = new Set();
    let pending = false;
    for (const ref of callers) {
      const axioms = decls[ref].logicalAxioms;
      if (snapshot && axioms === undefined) { pending = true; continue; }
      if (!Array.isArray(axioms) || axioms.some(name => !STANDARD.includes(name))) {
        bad('missing or nonstandard logical axiom audit for ' + ref);
        continue;
      }
      axioms.forEach(name => used.add(name));
    }
    if (pending) return { kind: 'logical', snapshot, callers };
    return { kind: 'logical', axioms: STANDARD.filter(name => used.has(name)), callers };
  }
  if (e.words) return {kind: 'context'};
  // A cited claim may have narrower Lean theorems. Only certify an arrow
  // touching it when both specific endpoints were selected and Lean connects them.
  const via = b.via?.[a.id];
  if ((a.k === 'ci' || b.k === 'ci') && !Array.isArray(via)) return {kind: 'cited'};
  const supplied = a.provides && !via && !proofPath(a, b);
  const premise = supplied || (a.k !== 'pr' && a.k !== 'ci');
  const [target, caller] = Array.isArray(via) ? via : [via, b.mainProof];
  // Pin a premise to a particular proof when a box has several routes.
  // The source of a premise must occur in the theorem's hypotheses.
  if (Array.isArray(via) && (via.length !== 2 || !decls[target] || !isThm(caller) ||
      (premise ? isThm(target) : !isThm(target))))
    bad('invalid Lean endpoints for ' + a.id + ' > ' + b.id);
  if (target && !a.lean?.includes(target)) bad('unknown source theorem for ' + a.id + ' > ' + b.id);
  if (caller && !b.lean?.includes(caller)) bad('unknown destination theorem for ' + a.id + ' > ' + b.id);
  const source = target ? { ...a, lean: [target] } : a;
  const match = premise ? premiseCheck : proofPath;
  const paths = (b.lean || []).filter(isThm).map(ref => match(source, { k: b.k, lean: [ref] })).filter(Boolean);
  let path = caller ? paths.find(p => p[0] === caller)
    : paths.sort((p, q) => p.length - q.length)[0];
  if (!path) return { kind: premise ? 'premise' : 'missing' };
  // A short path to a helper may hide a continuous proof through the
  // source's main theorem. Prefer that theorem when this caller uses it.
  // An explicit choice of endpoints always wins.
  if (!premise && !target && a.mainProof && path.at(-1) !== a.mainProof)
    path = proofPath({lean: [a.mainProof]}, {lean: [path[0]]}) || path;
  return { kind: premise ? 'premise' : 'proof', path, callers: paths.map(p => p[0]),
    ...(supplied ? { suppliedBy: a.suppliedBy || a.mainProof } : {}) };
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
require('./axioms').markBreaks(links, decls, byId);
// A single box may quote several different theorems. Check every one,
// including alternatives and the hypotheses introduced by Lean sections.
const owners = new Map();
for (const n of nodes.filter(n => n.k === 'as')) {
  const premises = (n.lean || []).filter(r => decls[r] && !isThm(r));
  if (!premises.length) bad('no named premise for ' + n.id);
  for (const r of premises) {
    if (!owners.has(r)) owners.set(r, new Set());
    owners.get(r).add(n.id);
  }
  if (!L.edges.some(e => e.from === n.id && links[e.from + '>' + e.to]?.path))
    bad('assumption with no checked use ' + n.id);
}
const parents = new Map(nodes.map(n => [n.id, []]));
for (const edge of L.edges) parents.get(edge.to).push(edge.from);
for (const n of nodes.filter(n => n.k === 'pr')) {
  const above = new Set(parents.get(n.id));
  for (const id of above) for (const parent of parents.get(id)) above.add(parent);
  for (const ref of (n.lean || []).filter(isThm)) for (const hyp of decls[ref].hyps) {
    for (const input of owners.get(hyp) || []) if (!above.has(input))
      bad(n.id + ' omits ' + input + ' used by ' + ref + ' through ' + hyp);
  }
}
const allMods = new Set(Object.keys(decls).map(k => k.split(':')[0]));
const totals = {files: allMods.size, theorems: Object.keys(decls).filter(isThm).length};
const refs = new Set(nodes.flatMap(n => n.lean || []));
/* The statement shown beside a box: its docstring and the declaration down to
   the proof. The line number is the GitHub link. */
const srcCache = {};
function srcLines(mod) {
  if (!srcCache[mod]) {
    const file = path.join(dir, '..', 'lean', 'FromAxioms', mod + '.lean');
    srcCache[mod] = fs.readFileSync(file, 'utf8').split('\n');
  }
  return srcCache[mod];
}
function declText(ref, d) {
  const lines = srcLines(ref.split(':')[0]);
  let j = d.line - 2;
  while (j >= 0 && lines[j].trim() === '') j--;
  while (j >= 0 && lines[j].trim().startsWith('@[')) {
    j--;
    while (j >= 0 && lines[j].trim() === '') j--;
  }
  let doc = '';
  /* /-- is a docstring. /-! and /- are module notes, so they are not the statement. */
  if (j >= 0 && lines[j].includes('-/')) {
    const end = j;
    let k = j;
    while (k >= 0 && !lines[k].includes('/-')) k--;
    if (k >= 0 && lines[k].includes('/--')) doc = lines.slice(k, end + 1).join('\n').trim();
  }
  // The compiled declaration range bounds the excerpt. A named argument
  // (x := value) or a local let in the statement does not start the proof.
  const source = lines.slice(d.line - 1, d.lastLine).join('\n').trim();
  if (!isThm(ref)) return (doc ? doc + '\n' : '') + source;
  let depth = 0, binding = false;
  const tokens = /--[^\n]*|\/-[\s\S]*?-\/|"(?:\\.|[^"\\])*"|\blet[I]?\b|[([{⟨⦃]|[)\]}⟩⦄]|:=/gu;
  let sig = source;
  for (const m of source.matchAll(tokens)) {
    const token = m[0];
    if ('([{⟨⦃'.includes(token)) depth++;
    else if (')]}⟩⦄'.includes(token)) depth--;
    else if (depth === 0 && token.startsWith('let')) binding = true;
    else if (depth === 0 && token === ':=') {
      if (binding) { binding = false; continue; }
      sig = source.slice(0, m.index).trimEnd();
      break;
    }
  }
  return (doc ? doc + '\n' : '') + sig;
}
const shown = {};
for (const ref of refs) {
  const d = decls[ref];
  if (!d) continue;
  if (!d.signature && !snapshot) bad('missing elaborated type for ' + ref);
  shown[ref] = { file: 'FromAxioms/' + ref.split(':')[0] + '.lean', line: d.line, kind: d.kind,
    text: declText(ref, d), signature: d.signature, hyps: d.hyps };
}
// Include the definitions named by each input type even if they have no
// separate box. These can be data types as well as physical hypotheses.
const inputs = {};
for (const ref of refs) for (const r of decls[ref]?.hyps || []) {
  if (shown[r] || inputs[r]) continue;
  const d = decls[r];
  inputs[r] = { file: 'FromAxioms/' + r.split(':')[0] + '.lean', line: d.line, kind: d.kind, text: declText(r, d) };
}
if (process.argv.includes('--strict')) {
  for (const [key, link] of Object.entries(links)) {
    if (link.kind === 'missing' || link.kind === 'context' || (link.kind === 'premise' && !link.path))
      bad('unverified dependency ' + key);
  }
}
if (!problems) fs.writeFileSync(path.join(dir, 'formal.js'),
  '/* Generated by map/tools/check.js. Proof paths run from caller to dependency. */\n' +
  'window.MAP_LEAN = ' + JSON.stringify(totals) + ';\n' +
  'window.MAP_LINKS = {\n' + Object.entries(links).map(([k, v]) =>
    '  ' + JSON.stringify(k) + ': ' + JSON.stringify(v)).join(',\n') + '\n};\n' +
  'window.MAP_DECLS = ' + JSON.stringify(shown) + ';\n' +
  'window.MAP_INPUTS = ' + JSON.stringify(inputs) + ';\n');

/* 6. Report coverage separately from errors in the data. */
const count = {}; nodes.forEach(n => { count[n.k] = (count[n.k] || 0) + 1; });
const mods = new Set([...refs].map(r => r.split(':')[0]));
console.log('boxes', nodes.length, JSON.stringify(count), ' arrows', L.edges.length, ' bends', bends);
console.log('canvas', L.W + ' x ' + L.H);
console.log('Lean names used', refs.size, 'from', mods.size, 'files; files never named:', [...allMods].filter(m => !mods.has(m)).join(', ') || 'none');
console.log('arrows by evidence', Object.fromEntries(Object.entries(byKind).map(([k, v]) => [k, v.length])));
console.log('premises checked in Lean (a theorem of the box takes the input):',
  (byKind.premise || []).filter(k => links[k].path).length, 'of', (byKind.premise || []).length);
for (const [k, v] of Object.entries(links))
  console.log(v.kind, k, v.path ? v.path.join(' -> ') : '');
console.log(problems ? problems + ' problems' : 'no problems');
process.exit(problems ? 1 : 0);
