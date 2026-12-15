#!/usr/bin/env node
/* Writes map/status-data.js for the status page and the map's color modes.
   Run from the repository after python3 map/tools/leanindex.py and node map/tools/check.js:
     node map/tools/status.js
   It reads the git history of main, the map data and the Lean proof index (decls.json). */
const fs = require('fs'), path = require('path'), vm = require('vm');
const { canonical } = require('../ids');
const { execFileSync } = require('child_process');
const ROOT = path.join(__dirname, '..', '..');
const git = (...args) => execFileSync('git', args, { cwd: ROOT, encoding: 'utf8', maxBuffer: 1 << 28,
  stdio: ['ignore', 'pipe', 'ignore'] });
/* Reuse identical blobs across commits. In particular, a map-only edit
   should not require a new git process for each file in the Lean library. */
const blobs = new Map();
function atCommit({ sha, date }) {
  const files = new Map();
  for (const entry of git('ls-tree', '-r', '-z', sha).split('\0')) {
    const end = entry.indexOf('\t');
    if (end < 0) continue;
    files.set(entry.slice(end + 1), entry.slice(0, end).split(' ')[2]);
  }
  const read = file => {
    const id = files.get(file);
    if (!id) return null;
    if (!blobs.has(id)) blobs.set(id, git('cat-file', 'blob', id));
    return blobs.get(id);
  };
  return point(date, sha.slice(0, 7), read, () => [...files.keys()]);
}

/* The map's boxes in a given version of the data files (null if they do not parse). */
function boxesFrom(read) {
  const ctx = { window: {} }; ctx.globalThis = ctx; vm.createContext(ctx);
  let any = false;
  for (const f of ['map/data-1.js', 'map/data-2.js', 'map/data-3.js', 'map/data-4.js', 'map/research.js', 'map/data.js']) {
    const text = read(f);
    if (text == null) continue;
    try { vm.runInContext(text, ctx); any = true; } catch (e) { return null; }
  }
  return any && Array.isArray(ctx.window.MAP_NODES) ? ctx.window.MAP_NODES : null;
}
function linksFrom(text) {
  if (text == null) return null;
  const ctx = { window: {} }; vm.createContext(ctx);
  try { vm.runInContext(text, ctx); } catch (e) { return null; }
  return ctx.window.MAP_LINKS || null;
}
const DECL = /^(@\[[^\]]*\]\s*)?((private|protected|noncomputable)\s+)*(theorem|lemma)\s/;
/* Lean text with its comments blanked out, newlines kept: a line of prose in a comment can start with
   the word theorem, and Lean's own index (decls.json, which the map counts) does not count it. Block
   comments nest; strings are skipped so a "--" or "/-" inside one is not taken for a comment. */
function stripComments(text) {
  let out = '', i = 0, depth = 0;
  const blank = c => (c === '\n' ? c : ' ');
  while (i < text.length) {
    const two = text.slice(i, i + 2);
    if (depth) {
      if (two === '/-') { depth++; out += '  '; i += 2; }
      else if (two === '-/') { depth--; out += '  '; i += 2; }
      else out += blank(text[i++]);
    } else if (two === '/-') { depth = 1; out += '  '; i += 2; }
    else if (two === '--') { while (i < text.length && text[i] !== '\n') { out += ' '; i++; } }
    else if (text[i] === '"') {
      out += text[i++];
      while (i < text.length && text[i] !== '"') { if (text[i] === '\\') out += text[i++]; out += text[i++] || ''; }
      if (i < text.length) out += text[i++];
    } else out += text[i++];
  }
  return out;
}
const counts = new Map();
function countTheorems(files) {
  let n = 0;
  for (const text of files) {
    if (!counts.has(text)) counts.set(text, stripComments(text).split('\n').filter(line => DECL.test(line)).length);
    n += counts.get(text);
  }
  return n;
}
/* A time in the same form as git's %cI, with the local offset, so every point of the history reads alike. */
function localIso(d) {
  const p = (v, k = 2) => String(Math.abs(v)).padStart(k, '0'), off = -d.getTimezoneOffset();
  return `${d.getFullYear()}-${p(d.getMonth() + 1)}-${p(d.getDate())}T${p(d.getHours())}:${p(d.getMinutes())}:` +
    `${p(d.getSeconds())}${off < 0 ? '-' : '+'}${p(Math.trunc(off / 60))}:${p(off % 60)}`;
}
function todoCounts(text, nodes) {
  if (text == null) return { open: null, done: null, proofs: null, unsolved: null };
  const lines = text.split(/\r?\n/);
  // Each task starts with a map ID on its own line. Older revisions used
  // inline IDs, plain-text labels or Markdown checkboxes.
  const labels = /^(?:OPEN  |DONE  |- \[[ x]\])/m.test(text);
  const ids = new Set((nodes || []).map(n => n.id));
  const isTask = (line, i) => labels
    ? line.startsWith('OPEN  ') || line.startsWith('- [ ]')
    : (ids.has(line) && /^  \S/.test(lines[i + 1])) || ids.has(/^(\S+)  \S/.exec(line)?.[1]);
  // Some older lists put more sections after the research questions. Identify
  // the original Markdown section by the introductory sentence under its heading.
  const start = lines.findIndex((l, i) => l === 'UNSOLVED' ||
    /^(?:\d+ +)?[A-Z]+ RESEARCH QUESTIONS$/.test(l) ||
    (l.startsWith('## ') && /^These (?:five are what the ledger|have no proof in the literature|are research questions)/.test(lines[i + 2])));
  const end = lines.findIndex((l, i) => i > start && /^(?:## |\d+ +[A-Z])/.test(l));
  const open = lines.filter(isTask).length;
  const done = lines.filter(l => l.startsWith('DONE  ') || l.startsWith('- [x]')).length;
  const unsolved = start < 0 ? null : lines.filter((l, i) =>
    i > start && (end < 0 || i < end) && isTask(l, i)).length;
  const proofs = unsolved == null ? null : open - unsolved;
  const split = lines.indexOf('OTHER SOLVED');
  const critical = split < 0 ? null : lines.slice(0, split).filter(isTask).length;
  return { open, done, proofs, unsolved, critical };
}
function point(date, sha, read, list) {
  const leanFiles = list().filter(f => /^lean\/FromAxioms\/[^/]+\.lean$/.test(f));
  const nodes = boxesFrom(read);
  const links = linksFrom(read('map/formal.js'));
  const kinds = {};
  if (links) Object.values(links).forEach(l => { kinds[l.kind] = (kinds[l.kind] || 0) + 1; });
  const todo = todoCounts(read('TODO') ?? read('TODO.md'), nodes);
  return {
    date, sha,
    files: leanFiles.length,
    theorems: countTheorems(leanFiles.map(f => read(f) || '')),
    boxes: nodes ? nodes.length : null,
    checked: nodes ? nodes.filter(n => n.k === 'pr').length : null,
    arrows: links ? Object.keys(links).length : null,
    proofArrows: links ? (kinds.proof || 0) : null,
    missingArrows: links ? (kinds.missing || 0) : null,
    todoOpen: todo.open, todoDone: todo.done, todoProofs: todo.proofs, todoUnsolved: todo.unsolved,
    ...(todo.critical == null ? {} : { todoCritical: todo.critical, todoOtherSolved: todo.proofs - todo.critical }),
    _nodes: nodes
  };
}

/* 1. history of main, oldest first, then the working tree */
const commits = git('log', '--first-parent', '--reverse', '--format=%H %cI', 'HEAD').trim().split('\n')
  .map(l => { const [sha, date] = l.split(' '); return { sha, date }; });
const history = commits.map(atCommit);
const tracked = git('ls-files').trim().split('\n');
const untrackedLean = fs.readdirSync(path.join(ROOT, 'lean', 'FromAxioms'))
  .filter(f => f.endsWith('.lean')).map(f => 'lean/FromAxioms/' + f);
const importsText = fs.readFileSync(path.join(ROOT, 'lean', 'FromAxioms.lean'), 'utf8');
/* Only modules the library imports count, so drafts in progress stay out. */
const imported = new Set([...importsText.matchAll(/^import FromAxioms\.(\S+)/gm)].map(m => 'lean/FromAxioms/' + m[1] + '.lean'));
const readNow = f => { try { return fs.readFileSync(path.join(ROOT, f), 'utf8'); } catch (e) { return null; } };
const nowList = () => [...new Set(tracked.concat(untrackedLean))].filter(f => !f.startsWith('lean/FromAxioms/') || imported.has(f));
history.push(point(localIso(new Date()), 'working tree', readNow, nowList));

/* 2. when each box was first checked by machine */
const firstChecked = {};
for (const p of history) for (const n of p._nodes || []) {
  // A change of URL keeps the date the result was first checked.
  if (n.k === 'pr') firstChecked[canonical(n.id)] ??= p.date;
}
history.forEach(p => { delete p._nodes; });

/* 3. which axioms each box reaches through compiled Lean proofs, and the Lean modules */
const { declarations: decls } = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json'), 'utf8'));
const nodes = boxesFrom(readNow);
const { readTasks, theoremIndex, taskGroups } = require('./catalogue');
const tasks = readTasks(readNow('TODO'), nodes);
const questions = tasks.filter(t => t.id).length;
const latest = history.at(-1);
if (latest.todoProofs !== tasks.length - questions || latest.todoUnsolved !== questions ||
    latest.todoCritical !== tasks.filter(t => t.section === 'Critical Path').length ||
    latest.todoOtherSolved !== tasks.filter(t => t.section === 'Other Solved').length)
  throw Error('TODO totals differ from the current map catalogue');
// Witnesses and examples on a starting box are not themselves premises.
const axiomDecl = {};
nodes.filter(n => n.k === 'ax' || n.k === 'setting').forEach(n => (n.lean || []).forEach(ref => { if (!['theorem', 'lemma'].includes(decls[ref].kind)) (axiomDecl[ref] ||= []).push(n.id); }));
function reach(refs) {
  const seen = new Set(), stack = refs.filter(r => decls[r]);
  while (stack.length) {
    const r = stack.pop();
    if (seen.has(r)) continue;
    seen.add(r);
    for (const u of decls[r].uses) if (!seen.has(u)) stack.push(u);
    for (const u of decls[r].stmt) if (!seen.has(u)) stack.push(u);
  }
  return seen;
}
const leanAxioms = {};
const used = new Set();
for (const n of nodes) {
  const seen = reach(n.lean || []);
  seen.forEach(r => used.add(r));
  const ax = new Set();
  seen.forEach(r => { for (const id of axiomDecl[r] || []) ax.add(id); });
  if (n.k !== 'ax' && n.k !== 'setting') leanAxioms[n.id] = [...ax].sort();
}
const isThm = d => d.kind === 'theorem' || d.kind === 'lemma';
const modules = {};
for (const [ref, d] of Object.entries(decls)) {
  const mod = ref.split(':')[0];
  const m = modules[mod] || (modules[mod] = { module: mod, theorems: 0, used: 0, defs: 0, boxes: [] });
  if (isThm(d)) { m.theorems++; if (used.has(ref)) m.used++; } else m.defs++;
}
for (const n of nodes) for (const ref of n.lean || []) {
  const m = modules[ref.split(':')[0]];
  if (m && !m.boxes.includes(n.id)) m.boxes.push(n.id);
}
for (const m of Object.values(modules)) {
  const text = readNow('lean/FromAxioms/' + m.module + '.lean');
  m.lines = text ? text.split('\n').length : null;
}

const out = { generated: localIso(new Date()), history, firstChecked, leanAxioms,
  modules: Object.values(modules).sort((p, q) => q.theorems - p.theorems) };
out.queues = {
  critical: taskGroups(tasks.filter(t => t.section === 'Critical Path')),
  other: taskGroups(tasks.filter(t => t.section === 'Other Solved')),
  research: taskGroups(tasks.filter(t => t.id))
};
const index = theoremIndex(nodes, decls);
if (index.length !== latest.theorems || index.filter(row => row[2] >= 0).length !==
    out.modules.reduce((s, m) => s + m.used, 0)) throw Error('Rebuild the Lean index before publishing');
const rows = items => '[\n' + items.map(item => '  ' + JSON.stringify(item)).join(',\n') + '\n];\n';
fs.writeFileSync(path.join(ROOT, 'map', 'catalogue-data.js'),
  '/* Generated by map/tools/status.js. Theorem rows give name, source line, distance and nearest boxes. */\n' +
  'window.MAP_TASKS = ' + rows(tasks) + 'window.MAP_THEOREMS = ' + rows(index));
fs.writeFileSync(path.join(ROOT, 'map', 'status-data.js'),
  '/* Generated by map/tools/status.js. Do not edit. */\nwindow.MAP_STATUS = ' + JSON.stringify(out) + ';\n');
console.log('history points', history.length, '| boxes first checked', Object.keys(firstChecked).length,
  '| modules', out.modules.length, '| latest', JSON.stringify(history[history.length - 1]));
