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

/* 2. every Lean name exists. Checked boxes must name one. Axioms, assumptions
   and the setting may name the declaration that states them. */
for (const n of nodes) {
  if (n.k === 'pr' && !(n.lean && n.lean.length)) bad(n.id + ' is a checked box without Lean names');
  for (const ref of n.lean || []) {
    const d = decls[ref];
    if (!d) bad('no such Lean declaration: ' + ref + ' (in ' + n.id + ')');
  }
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

/* 3a. short names. Every box but the axioms and the setting has a short name n, shown when the map is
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
  if (n.k === 'ax' || n.k === 'setting') continue;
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
  const targets = new Set((a.lean || []).filter(isThm));
  const queue = (b.lean || []).filter(isThm).map(ref => [ref]), seen = new Set();
  for (let i = 0; i < queue.length; i++) {
    const path = queue[i], ref = path[path.length - 1];
    if (path.length > 1 && targets.has(ref)) return path;
    if (seen.has(ref)) continue;
    seen.add(ref);
    for (const dep of decls[ref].uses) if (!seen.has(dep)) queue.push(path.concat(dep));
  }
  return null;
}
/* A premise is checked when a theorem named on the destination box takes one of the source's
   Lean names as a hypothesis (an axiom or an assumption), or uses it in its statement (the
   setting, which defines the objects). 'hyps' and 'stmt' come from MapIndex.lean; a
   conclusion of the form not P counts P as a hypothesis. The path is [theorem, name]. */
function premiseCheck(a, b) {
  if (!['setting', 'ax', 'as'].includes(a.k) || b.k !== 'pr') return null;
  const src = new Set(a.lean || []), field = a.k === 'setting' ? 'stmt' : 'hyps';
  for (const ref of (b.lean || []).filter(isThm))
    for (const name of decls[ref][field] || []) if (src.has(name)) return [ref, name];
  return null;
}
function classify(a, b, e) {
  if (a.k === 'op' || b.k === 'op') return {kind: 'open'};
  if (a.k === 'ci' || b.k === 'ci') return {kind: 'cited'};
  if (e.words) return {kind: 'context'};
  if (a.k !== 'pr' || b.k !== 'pr') {
    const path = premiseCheck(a, b);
    return path ? {kind: 'premise', path} : {kind: 'premise'};
  }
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
  const out = [];
  const start = d.line - 1;
  const nextDecl = /^(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class)\b/;
  const nextStop = /^(namespace|end|variable|section|open|set_option)\b|^\//;
  for (let i = start; i < Math.min(lines.length, start + 16); i++) {
    const row = lines[i];
    if (i > start && !/^\s/.test(row) && (nextDecl.test(row.trim()) || nextStop.test(row.trim()))) break;
    const at = row.indexOf(':=');
    if (at >= 0) {
      const rest = row.slice(at + 2).trim();
      out.push(rest === '' || rest === 'by' || rest.startsWith('by ') || rest.length > 80
        ? row.slice(0, at).trimEnd() : row.trimEnd());
      break;
    }
    out.push(row.trimEnd());
  }
  let text = (doc ? doc + '\n' : '') + out.join('\n').trim();
  if (text.length > 900) text = text.slice(0, 900).trimEnd() + ' …';
  return text;
}
const shown = {};
for (const ref of refs) {
  const d = decls[ref];
  if (!d) continue;
  shown[ref] = { file: 'FromAxioms/' + ref.split(':')[0] + '.lean', line: d.line, kind: d.kind, text: declText(ref, d) };
}
if (!problems) fs.writeFileSync(path.join(dir, 'formal.js'),
  '/* Generated by map/tools/check.js. Proof paths run from caller to dependency. */\n' +
  'window.MAP_LEAN = ' + JSON.stringify(totals) + ';\n' +
  'window.MAP_LINKS = {\n' + Object.entries(links).map(([k, v]) =>
    '  ' + JSON.stringify(k) + ': ' + JSON.stringify(v)).join(',\n') + '\n};\n' +
  'window.MAP_DECLS = ' + JSON.stringify(shown) + ';\n');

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
if (process.argv.includes('--strict') && byKind.missing?.length)
  bad(byKind.missing.length + ' arrows between checked boxes still lack a Lean proof path');
console.log(problems ? problems + ' problems' : 'no problems');
process.exit(problems ? 1 : 0);
