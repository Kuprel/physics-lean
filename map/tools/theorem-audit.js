// Logical axioms come from Lean. Numbered premises come from the same
// hypothesis matches and proof edges as the map, starting at each theorem.
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const { mappedInputs, premisePath } = require('./axioms');
const { STANDARD: standard } = require('../model');

function readLeanIndex() {
  const data = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json'), 'utf8'));
  const current = data.sources && data.declarations && Object.entries(data.sources).every(([file, sha]) => {
    const src = path.join(__dirname, '..', '..', 'lean', file);
    return fs.existsSync(src) && createHash('sha256').update(fs.readFileSync(src)).digest('hex') === sha;
  });
  if (!current) throw Error('The Lean proof index is stale. Run python3 map/tools/leanindex.py first.');
  return data;
}

function numberedPremises(nodes, decls, index) {
  const callers = new Map();
  for (const [ref, d] of Object.entries(decls)) for (const dep of d.uses) {
    if (!callers.has(dep)) callers.set(dep, []);
    callers.get(dep).push(ref);
  }
  const paths = {};
  // Walk backwards from matched hypotheses. A set handles shared helpers
  // and cycles without retracing the entire library for every theorem.
  for (const { id, names } of mappedInputs(nodes, decls)) {
    const direct = new Set();
    for (const [ref] of index) if (premisePath(decls, ref, names)) direct.add(ref);
    const reached = new Set(direct);
    for (const ref of reached) for (const caller of callers.get(ref) || []) reached.add(caller);
    const label = id.split('-')[0].toUpperCase();
    for (const [ref] of index) if (reached.has(ref)) {
      const entry = paths[ref] ??= { direct: [], via: [] };
      entry[direct.has(ref) ? 'direct' : 'via'].push(label);
    }
  }
  // A proof can supply a numbered premise internally. Keep the path and
  // flag the narrower case where the theorem takes no project inputs.
  for (const [ref, entry] of Object.entries(paths)) {
    if (!entry.direct.length && decls[ref].noProjectInputs === true) entry.noProjectInputs = true;
  }
  return paths;
}

// A review covers the claim and the sources of its listed statements,
// including their definitions. Changing that scope invalidates the review.
function reviewDigest(node, decls, sources) {
  const refs = new Set(node.lean);
  for (const ref of refs) {
    for (const dep of [...decls[ref].stmt, ...decls[ref].uses]) refs.add(dep);
  }
  const files = [...new Set([...refs].map(r => 'FromAxioms/' + r.split(':')[0] + '.lean'))].sort();
  const hashes = files.map(file => {
    if (!sources[file]) throw Error('Missing source hash for ' + file);
    return [file, sources[file]];
  });
  const { id, l, t, x, g, eq, math, mainProof, lean, d } = node;
  return createHash('sha256').update(JSON.stringify({ id, l, t, x, g, eq, math, mainProof, lean, d, hashes })).digest('hex');
}

function theoremAudit(nodes, decls, index, sources, snapshot) {
  if (snapshot && !/^[a-f0-9]{40}$/.test(snapshot)) throw Error('Invalid proof snapshot revision');
  const numbered = numberedPremises(nodes, decls, index);
  // One digit per catalogue row. Bits 1, 2 and 4 encode the three axioms.
  // Zero is a checked empty set. Only an explicitly versioned source
  // snapshot can have pending entries, represented by a question mark.
  const masks = new Map();
  for (const [ref] of index) {
    const axioms = decls[ref].logicalAxioms;
    if (snapshot && axioms === undefined) {
      masks.set(ref, '?');
      continue;
    }
    if (!Array.isArray(axioms)) throw Error('Run map/tools/leanindex.py to audit ' + ref);
    let mask = 0;
    for (const name of axioms) {
      const bit = standard.indexOf(name);
      if (bit < 0) throw Error('Unexpected logical axiom ' + name + ' in ' + ref);
      mask |= 1 << bit;
    }
    masks.set(ref, mask);
  }
  const results = {};
  for (const n of nodes.filter(n => n.k === 'pr')) {
    const proofs = n.lean.filter(r => ['theorem', 'lemma'].includes(decls[r].kind));
    if (!proofs.length || proofs.some(r => !masks.has(r))) throw Error('Missing proof audit for ' + n.id);
    const logical = proofs.some(ref => masks.get(ref) === '?') ? null :
      proofs.reduce((mask, ref) => mask | masks.get(ref), 0);
    const check = results[n.id] = { logical, count: proofs.length };
    // Absence of an indexed path alone cannot discharge a model hypothesis.
    if (n.mathReview?.note?.trim() && !proofs.some(r => numbered[r]) &&
        n.mathReview.digest === reviewDigest(n, decls, sources)) check.review = n.mathReview.note;
  }
  return { standard, snapshot, logical: [...masks.values()].join(''), numbered, results };
}

module.exports = { readLeanIndex, theoremAudit, numberedPremises, reviewDigest };
