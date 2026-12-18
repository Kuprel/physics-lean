#!/usr/bin/env node
/* Orders Assumptions by use and Solved by relevance. Solved Pure follows
   todo.txt from foundations to applications. Both solved sections respect prerequisites.
   Writes map/status-data.js for the status page and the map's color modes.
   Run from the repository after python3 map/tools/leanindex.py and node map/tools/check.js:
     node map/tools/status.js
   It reads the git history of main, the map data and the Lean proof index (decls.json). */
const fs = require('fs'), path = require('path'), vm = require('vm');
const { canonical } = require('../ids');
const { readTasks, theoremIndex, todoCounts, orderAssumptions, orderSolved } = require('./catalogue');
const { execFileSync } = require('child_process');
const ROOT = path.join(__dirname, '..', '..');
const git = (...args) => execFileSync('git', args, { cwd: ROOT, encoding: 'utf8', maxBuffer: 1 << 28,
  stdio: ['ignore', 'pipe', 'ignore'] });
/* Reuse identical blobs across commits. In particular, a map-only edit
   should not require a new git process for each file in the Lean library. */
const blobs = new Map();
// Recover historical proof dates even after a bookmark has been retired.
const historicalNames = new Map();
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
  const renames = read('map/ID-changes.md') || '';
  for (const [, oldId, id] of renames.matchAll(/^\| `([\w-]+)` \| \[`([\w-]+)`\]/gm))
    historicalNames.set(oldId, id);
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
function point(date, sha, read, list) {
  const leanFiles = list().filter(f => /^lean\/FromAxioms\/[^/]+\.lean$/.test(f));
  const nodes = boxesFrom(read);
  const links = linksFrom(read('map/formal.js'));
  const kinds = {};
  if (links) Object.values(links).forEach(l => { kinds[l.kind] = (kinds[l.kind] || 0) + 1; });
  const todo = todoCounts(read('todo.txt') ?? read('TODO') ?? read('TODO.md'), nodes);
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
    ...(todo.critical == null ? {} : { todoCritical: todo.critical,
      todoOtherSolved: todo.proofs - todo.critical - (todo.assumptions ?? 0) }),
    ...(todo.assumptions == null ? {} : { todoAssumptions: todo.assumptions }),
    ...(todo.solvedPure == null ? {} : { todoSolvedPure: todo.solvedPure }),
    ...(todo.unsolvedPure == null ? {} : { todoUnsolvedPure: todo.unsolvedPure }),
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
const currentNodes = history.at(-1)._nodes;
const openIds = new Set(currentNodes.filter(n => n.k === 'op').map(n => n.id));
for (const p of history) for (const n of p._nodes || []) {
  if (n.k !== 'pr') continue;
  // A change of URL keeps the date the result was first checked.
  let id = canonical(historicalNames.get(n.id) || n.id);
  // A reopened question may now have a separate box for the narrower proof.
  if (openIds.has(id)) {
    if (!n.mainProof) continue;
    id = currentNodes.find(box => box.k === 'pr' && box.mainProof === n.mainProof)?.id;
    if (!id) continue;
  }
  firstChecked[id] ??= p.date;
}
history.forEach(p => { delete p._nodes; });

/* 3. which axioms each box reaches through compiled Lean proofs, and the Lean modules */
const { readLeanIndex, theoremAudit } = require('./theorem-audit');
const { sources, declarations: decls, snapshot } = readLeanIndex();
const nodes = boxesFrom(readNow);
const todo = readNow('todo.txt');
const graph = require('../model').build({nodes, links: linksFrom(readNow('map/formal.js')), layout: require('../layout')});
const ranked = orderAssumptions(todo, readTasks(todo, nodes), graph);
const ordered = orderSolved(ranked, readTasks(ranked, nodes), graph);
const tasks = readTasks(ordered, nodes);
const assumptionTasks = tasks.filter(t => t.section === 'Assumptions');
const assumptionIds = [...new Set(assumptionTasks.map(t => t.parent))];
const questions = tasks.filter(t => t.id).length;
const latest = history.at(-1);
if (latest.todoProofs !== tasks.length - questions || latest.todoUnsolved !== questions ||
    latest.todoCritical !== tasks.filter(t => t.section === 'Critical Path').length ||
    latest.todoAssumptions !== assumptionTasks.length ||
    latest.todoOtherSolved !== tasks.filter(t => t.section === 'Solved' || t.section === 'Solved Pure').length ||
    (latest.todoSolvedPure ?? 0) !== tasks.filter(t => t.section === 'Solved Pure').length ||
    (latest.todoUnsolvedPure ?? 0) !== tasks.filter(t => t.section === 'Unsolved Pure').length)
  throw Error('TODO totals differ from the current map catalogue');
// Library coverage also includes definitions and statements. The proof
// classification below follows a theorem's proof and its actual premises.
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
const trace = require('./axioms').proofInputs(nodes, decls);
const leanAxioms = {}, axiomPaths = {};
const used = new Set();
for (const n of nodes) {
  const seen = reach(n.lean || []);
  seen.forEach(r => used.add(r));
  if (n.k === 'ax') continue;
  const paths = trace(n);
  leanAxioms[n.id] = Object.keys(paths).sort((a, b) => parseInt(a.slice(1), 10) - parseInt(b.slice(1), 10));
  if (leanAxioms[n.id].length) axiomPaths[n.id] = paths;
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

const out = { generated: localIso(new Date()), history, firstChecked, leanAxioms, axiomPaths, assumptionIds,
  modules: Object.values(modules).sort((p, q) => q.theorems - p.theorems) };
const index = theoremIndex(nodes, decls);
// Keep the logical axiom sets in the same file as their catalogue rows.
// The map needs only the summary for each box.
const { results, ...audit } = theoremAudit(nodes, decls, index, sources, snapshot);
out.proofAudit = { standard: audit.standard, snapshot, results };
if (index.length !== latest.theorems || index.filter(row => row[2] >= 0).length !==
    out.modules.reduce((s, m) => s + m.used, 0)) throw Error('Rebuild the Lean index before publishing');
const rows = items => '[\n' + items.map(item => '  ' + JSON.stringify(item)).join(',\n') + '\n];\n';
if (readNow('todo.txt') !== todo) throw Error('todo.txt changed while generating Status. Rerun to include the changes.');
if (ordered !== todo) fs.writeFileSync(path.join(ROOT, 'todo.txt'), ordered);
fs.writeFileSync(path.join(ROOT, 'map', 'catalogue-data.js'),
  '/* Generated by map/tools/status.js. Theorem rows give name, source line, distance and nearest boxes. */\n' +
  'window.MAP_TASKS = ' + rows(tasks) + 'window.MAP_THEOREMS = ' + rows(index) +
  'window.MAP_THEOREM_AUDIT = ' + JSON.stringify(audit) + ';\n');
fs.writeFileSync(path.join(ROOT, 'map', 'status-data.js'),
  '/* Generated by map/tools/status.js. Do not edit. */\nwindow.MAP_STATUS = ' + JSON.stringify(out) + ';\n');
console.log('history points', history.length, '| boxes first checked', Object.keys(firstChecked).length,
  '| modules', out.modules.length, '| latest', JSON.stringify(history[history.length - 1]));
