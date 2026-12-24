// These checks consume the compiled type, constructor and proof dependencies
// exported by Lean. The catalogue also lists proofs that are ineligible for the map.
const { createHash } = require('node:crypto');
const fs = require('node:fs'), path = require('node:path');
const { STANDARD: standard } = require('../model');
const registered = {};
require('./registry').registry(registered);

function readLeanIndex() {
  const data = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json'), 'utf8'));
  const current = data.sources && data.declarations && Object.entries(data.sources).every(([file, sha]) => {
    const src = path.join(__dirname, '..', '..', 'lean', file);
    return fs.existsSync(src) && createHash('sha256').update(fs.readFileSync(src)).digest('hex') === sha;
  });
  if (!current) throw Error('The Lean proof index is stale. Run python3 -B map/tools/reindex.py first.');
  if (data.snapshot && !/^[a-f0-9]{40}$/.test(data.snapshot)) throw Error('Invalid proof snapshot revision');
  return data;
}

function logic(ref, d) {
  if (!Array.isArray(d.logicalAxioms)) throw Error('Missing Lean axiom audit for ' + ref);
  let mask = 0;
  for (const name of d.logicalAxioms) {
    const bit = standard.indexOf(name);
    if (bit < 0) throw Error('Unexpected logical axiom ' + name + ' in ' + ref);
    mask |= 1 << bit;
  }
  return mask;
}

function selected(n, decls) {
  const ref = n.mainProof, d = decls[ref];
  if (!['theorem', 'lemma'].includes(d?.kind) || d.private ||
      n.lean?.length !== 1 || n.lean[0] !== ref) throw Error('Expected one public proof for ' + n.id);
  const logical = logic(ref, d);
  const inputs = d.inputs || [], args = d.arguments || [];
  if (inputs.some(t => !/^[AC][1-9]\d*$/.test(t)) || new Set(inputs).size !== inputs.length ||
      args.some(t => !inputs.includes(t))) throw Error('Invalid or experimental source on ' + ref);
  const specialization = /^[MU][1-9]\d*$/.test(n.code) && ref.startsWith('physics/') &&
    registered[n.code] === ref;
  if (/^[MU][1-9]\d*$/.test(n.code)) {
    if (inputs.length || (!ref.startsWith('math/') && !specialization)) throw Error('Non-math input on ' + ref);
  } else if (!/^P[1-9]\d*$/.test(n.code) || !ref.startsWith('physics/') ||
             !(args.some(t => t.startsWith('A')) || inputs.some(t => t.startsWith('C')))) {
    throw Error('Expected a physics axiom in an argument or a constant on ' + ref);
  }
  // Reading links must be public mathematics used in the proof body.
  // They do not create new nodes or contribute synthetic edges.
  if (n.mathSteps?.length) {
    const reached = new Set([ref]);
    for (const caller of reached) for (const dep of decls[caller].uses) reached.add(dep);
    for (const [label, step] of n.mathSteps) {
      const theorem = decls[step];
      const eligible = step.startsWith('math/') || (specialization && step.startsWith('physics/'));
      if (!label || !eligible || !reached.has(step) || !theorem ||
          theorem.private || theorem.inputs?.length || !['theorem', 'lemma'].includes(theorem.kind))
        throw Error('Invalid mathematical step ' + step + ' on ' + ref);
      logic(step, theorem);
    }
  }
  return { proof: ref, logical, inputs, arguments: args };
}

// One digit per named theorem. Its three bits record a subset of the standard
// axioms. Zero is a checked empty set. Inputs include references via helpers.
function theoremAudit(nodes, decls, index, snapshot) {
  const numbered = {}, results = {};
  const logical = index.map(([ref]) => {
    const d = decls[ref];
    if (d.inputs?.length) {
      const direct = d.arguments;
      numbered[ref] = { direct, via: d.inputs.filter(tag => !direct.includes(tag)) };
    }
    return logic(ref, d);
  }).join('');
  for (const n of nodes) if (n.k === 'pr') results[n.id] = selected(n, decls);
  return { standard, snapshot, logical, numbered, results };
}

// Stop each path at its first selected proof. Uses contains only body
// dependencies. A shared definition or an occurrence in a type is insufficient.
function nearest(ref, decls, owners) {
  const parents = new Map([[ref, null]]), paths = new Map();
  for (const caller of parents.keys()) {
    if (caller !== ref && owners.has(caller)) {
      const path = [];
      for (let p = caller; p; p = parents.get(p)) path.push(p);
      paths.set(owners.get(caller), path.reverse());
      continue;
    }
    for (const dep of decls[caller].uses) if (!parents.has(dep)) parents.set(dep, caller);
  }
  return paths;
}

// Both the displayed map and the full proof graph use the same reduction.
// Keep the original dependency index intact for the audit and the catalogue.
function proofDependencies(owners, decls) {
  const near = new Map();
  for (const [ref, n] of owners) near.set(n, nearest(ref, decls, owners));

  // Retain only a shortest witness for each edge of the transitive reduction.
  const memo = new Map(), visiting = new Set();
  function ancestors(n) {
    if (visiting.has(n)) throw Error('Dependency cycle through ' + (n.id || n));
    if (!memo.has(n)) {
      visiting.add(n);
      const above = new Set();
      for (const p of near.get(n).keys()) {
        above.add(p);
        for (const a of ancestors(p)) above.add(a);
      }
      visiting.delete(n);
      memo.set(n, above);
    }
    return memo.get(n);
  }
  let removed = 0;
  for (const candidates of near.values()) {
    const indirect = new Set();
    for (const p of candidates.keys()) for (const a of ancestors(p)) indirect.add(a);
    for (const p of candidates.keys()) if (indirect.has(p)) {
      candidates.delete(p);
      removed++;
    }
  }
  return { edges: near, removed };
}

function fullProofGraph(decls) {
  const owners = new Map();
  for (const [ref, d] of Object.entries(decls)) {
    if (Array.isArray(d.logicalAxioms)) owners.set(ref, ref);
  }
  return proofDependencies(owners, decls);
}

function proofGraph(nodes, decls) {
  const owners = new Map(), byCode = new Map(), roots = new Map();
  for (const n of nodes) {
    if (byCode.has(n.code)) throw Error('Duplicate code ' + n.code);
    byCode.set(n.code, n);
    if (n.k !== 'pr') continue;
    if (owners.has(n.mainProof)) throw Error('Repeated proof ' + n.mainProof);
    owners.set(n.mainProof, n);
    const { logical, inputs } = selected(n, decls);
    const labels = standard.flatMap((_, i) => logical & (1 << i) ? ['L' + (i + 1)] : []);
    roots.set(n, new Set([...labels, ...inputs]));
  }
  const { edges } = proofDependencies(owners, decls);
  const links = {};
  for (const [n, candidates] of edges) {
    const extra = new Set(roots.get(n));
    for (const [p, path] of candidates) {
      for (const code of roots.get(p)) {
        if (!roots.get(n).has(code)) throw Error(n.id + ' is missing ' + code + ' from ' + p.id);
        extra.delete(code);
      }
      links[p.id + '>' + n.id] = { kind: 'proof', path };
    }
    const d = decls[n.mainProof];
    for (const code of roots.get(n)) {
      const src = byCode.get(code);
      if (src?.id !== code.toLowerCase()) throw Error('Unknown source ' + code + ' for ' + n.id);
      const key = src.id + '>' + n.id;
      if (code[0] === 'L') {
        if (src.declaration !== standard[+code.slice(1) - 1]) throw Error('Incorrect Lean source ' + code);
        if (extra.has(code)) links[key] = { kind: 'logical', axioms: [src.declaration] };
        continue;
      }
      const path = d.paths?.[code];
      if (!Array.isArray(path) || path.length < 2 || path[0] !== n.mainProof || path.at(-1) !== src.lean?.[0])
        throw Error('Missing source witness for ' + key);
      if (extra.has(code)) links[key] = { kind: code[0] === 'C' ? 'numerical' : 'premise',
        path, argument: d.arguments.includes(code) };
    }
  }
  return links;
}

module.exports = { readLeanIndex, theoremAudit, proofGraph, fullProofGraph };
