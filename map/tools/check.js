#!/usr/bin/env node
// Build the map from the selected proofs and Lean's dependency graph.
const fs = require('node:fs'), path = require('node:path');
const { dir, loadMap, publish } = require('./registry');
const { readTasks, checkBranches } = require('./catalogue');
const { proofGraph, readLeanIndex } = require('./theorem-audit');
const { MAP_NODES: nodes, MAP_REGISTRY: registry, MAP_BRANCHES: branches, MAP_SOURCES: works } = loadMap();
const { declarations: decls, snapshot, checked } = readLeanIndex();
const isThm = ref => ['theorem', 'lemma'].includes(decls[ref]?.kind);

checkBranches(branches, nodes);
const tasks = readTasks(fs.readFileSync(path.join(dir, '../todo.txt'), 'utf8'), nodes);
const links = proofGraph(nodes, decls);
const byId = new Map(), cited = new Set();
const kinds = { logic: 'L', ax: 'A', constant: 'C', op: 'U', pr: 'MPU' };
for (const n of nodes) {
  if (byId.has(n.id) || !/^[a-z0-9-]+$/.test(n.id)) throw Error('Invalid or repeated id ' + n.id);
  if (!n.code || !kinds[n.k]?.includes(n.code[0])) throw Error('Incorrect registry entry for ' + n.id);
  if (!n.t || !n.l || !n.s || (n.k === 'pr' && !n.x)) throw Error('Missing statement on ' + n.id);
  const formula = n.math || n.eq;
  if (typeof formula !== 'string' || !formula.trim()) throw Error('Missing mathematical definition on ' + n.id);
  if (n.k === 'ax' || n.k === 'constant') {
    if (n.lean?.length !== 1 || n.lean[0].split(':')[1] !== n.declaration ||
        !decls[n.lean[0]] || isThm(n.lean[0])) throw Error('Incorrect physical input on ' + n.id);
  }
  if (n.src !== undefined && !Array.isArray(n.src)) throw Error('Invalid source list on ' + n.id);
  for (const ref of n.src || []) {
    const key = ref.split('#')[0];
    if (!works[key]) throw Error('Unknown publication ' + ref + ' on ' + n.id);
    cited.add(key);
  }
  if (n.d?.length) throw Error('Unexpected manual dependency on ' + n.id);
  n.d = [];
  byId.set(n.id, n);
}
if (nodes.length !== Object.keys(registry).length) throw Error('The map and registry cover different results');
for (const n of nodes) for (const id of n.related || []) {
  if (!byId.has(id) || n.id === id) throw Error('Invalid reading link ' + id + ' on ' + n.id);
}
// Only open questions occur in TODO, in the order of their stable U numbers.
let lastQuestion = 0;
for (const t of tasks.filter(t => t.id)) {
  const number = Number(byId.get(t.id).code.slice(1));
  const target = decls[byId.get(t.id).targetRef];
  if (target?.kind !== 'def' || target.line !== t.targetLine || !target.signature)
    throw Error('Missing checked Lean definition for ' + t.id);
  if (!Number.isInteger(number) || number <= lastQuestion) throw Error('Open question out of order ' + t.id);
  lastQuestion = number;
}
const used = new Set();
for (const key of Object.keys(links)) {
  const [from, to] = key.split('>');
  if (byId.get(from).r >= byId.get(to).r) throw Error('Dependency points up ' + key);
  byId.get(to).d.push(from);
  used.add(from);
}
for (const n of nodes) if (['logic', 'ax', 'constant'].includes(n.k) && !used.has(n.id))
  throw Error('Unused source ' + n.id);
for (const [key, w] of Object.entries(works)) {
  if (!/^[a-z][a-z0-9]*$/.test(key) || !cited.has(key)) throw Error('Invalid or unused publication ' + key);
  if (['a', 't', 'v', 'u'].some(k => typeof w[k] !== 'string' || !w[k].trim()) ||
      !Number.isInteger(w.y) || w.y < 1600 || !/^https:\/\/\S+$/.test(w.u)) throw Error('Invalid publication ' + key);
}
const L = require('./routes').buildRoutes(nodes);
for (const h of L.headings) for (const id of h.ids)
  if (!byId.has(id)) throw Error('Unknown zoom target ' + id);

// Every sidebar statement uses a compiled signature and a source link.
// Include the source definitions mentioned in arguments even if they have no box.
const refs = new Set(nodes.flatMap(n => n.targetRef ? [n.targetRef] : n.lean || []));
const files = new Map();
// Retain local binders in the source excerpt. Show the complete type separately.
function statement(source) {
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
  return sig;
}
function excerpt(ref) {
  const { kind, line, lastLine, signature, hyps } = decls[ref];
  const file = ref.split(':')[0] + '.lean';
  if (!files.has(file)) files.set(file, fs.readFileSync(path.join(dir, '../lean', file), 'utf8').split('\n'));
  const lines = files.get(file);
  let start = line - 1, j = start - 1;
  while (j >= 0 && (!lines[j].trim() || lines[j].trim().startsWith('@['))) j--;
  if (j >= 0 && lines[j].trim().endsWith('-/')) {
    while (j > 0 && !lines[j].includes('/-')) j--;
    if (lines[j].trim().startsWith('/--')) start = j;
  }
  const doc = lines.slice(start, line - 1);
  const source = lines.slice(line - 1, lastLine).join('\n');
  const text = [...doc, isThm(ref) ? statement(source) : source].join('\n').trim();
  return { file, line, kind, text, signature, hyps };
}
const shown = {}, inputs = {};
for (const ref of refs) {
  if (!decls[ref].signature) throw Error('Missing elaborated type for ' + ref);
  shown[ref] = excerpt(ref);
  for (const h of decls[ref].hyps) if (!refs.has(h) && !inputs[h]) inputs[h] = excerpt(h);
}

const totals = { files: new Set(Object.keys(decls).map(ref => ref.split(':')[0])).size,
  theorems: Object.keys(decls).filter(isThm).length, checked, snapshot };
// These reading links need exact lines before the full theorem catalogue loads.
const stepLines = Object.fromEntries(nodes.flatMap(n => n.mathSteps || []).map(([, ref]) => [ref, decls[ref].line]));
publish('formal.js', '/* Generated by map/tools/check.js. Proof paths run from caller to dependency. */\n' +
  'window.MAP_LEAN = ' + JSON.stringify(totals) + ';\n' +
  'window.MAP_STEP_LINES = ' + JSON.stringify(stepLines) + ';\n' +
  'window.MAP_LINKS = {\n' + Object.entries(links).map(([k, v]) =>
    '  ' + JSON.stringify(k) + ': ' + JSON.stringify(v)).join(',\n') + '\n};\n' +
  'window.MAP_DECLS = ' + JSON.stringify(shown) + ';\n' +
  'window.MAP_INPUTS = ' + JSON.stringify(inputs) + ';\n');
console.log(nodes.length + ' nodes, ' + L.edges.length + ' dependencies, ' + totals.theorems +
  ' named proofs, ' + checked + ' audited proofs including generated declarations.');
