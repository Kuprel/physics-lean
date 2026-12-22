const test = require('node:test'), assert = require('node:assert/strict');
const { STANDARD } = require('../model');
const { theoremAudit, proofGraph, fullProofGraph } = require('./theorem-audit');
const { loadMap } = require('./registry');

const proof = (ref, code) => ({ id: ref.split(':')[1], k: 'pr', mainProof: ref, lean: [ref], code });
function auditFixture(code = 'M1') {
  const ref = code[0] === 'M' ? 'math/One:plain' : 'physics/Two:result';
  const n = proof(ref, code);
  const d = { kind: 'lemma', logicalAxioms: [], uses: [], stmt: [], inputs: [], arguments: [] };
  const decls = { [ref]: d };
  return { n, d, ref, decls, audit: () => theoremAudit([n], decls, [[ref]]) };
}

test('the full theorem directory reports every exact logical subset, including zero', () => {
  const decls = {}, index = [];
  for (let i = 0; i < 8; i++) {
    const ref = 'math/One:thm' + i;
    decls[ref] = { logicalAxioms: STANDARD.filter((_, j) => i & (1 << j)) };
    index.push([ref]);
  }
  assert.equal(theoremAudit([], decls, index).logical, '01234567');
});

test('missing evidence, nonstandard logical axioms and private proofs are rejected', () => {
  const { d, audit } = auditFixture();
  delete d.logicalAxioms;
  assert.throws(audit, /Missing Lean axiom audit/);
  for (const name of ['custom', 'sorryAx', 'Lean.trustCompiler']) {
    d.logicalAxioms = [name];
    assert.throws(audit, /Unexpected logical axiom/);
  }
  d.logicalAxioms = STANDARD;
  d.private = true;
  assert.throws(audit, /one public proof/);
});

test('a source reached through a helper still excludes a math result', () => {
  const { d, audit } = auditFixture();
  for (const tag of ['E5', 'A1', 'C4']) {
    d.inputs = [tag];
    assert.throws(audit, /experimental|Non-math input/);
  }
});

test('an existing specialization keeps its ID and still excludes physical premises', () => {
  const ref = 'physics/KitaevStrict:Theory.KitaevStrict.first_zero_target';
  const n = proof(ref, 'U6');
  const { d } = auditFixture();
  const audit = () => theoremAudit([n], { [ref]: d }, [[ref]]);
  assert.doesNotThrow(audit);
  d.inputs = ['C1'];
  assert.throws(audit, /Non-math input/);
  d.inputs = [];
  n.code = 'M1';
  assert.throws(audit, /Non-math input/);
});

test('an experimental reference stays searchable but excludes the entire displayed proof', () => {
  const { d, decls, ref, audit } = auditFixture('P1');
  d.inputs = ['A1', 'C2', 'E5'];
  d.arguments = ['A1'];
  assert.throws(audit, /experimental/);
  assert.deepEqual(theoremAudit([], decls, [[ref]]).numbered[ref], { direct: ['A1'], via: ['C2', 'E5'] });
  d.inputs.pop();
  assert.deepEqual(audit().results.result.inputs, ['A1', 'C2']);
});

test('a physical label requires an actual law in the arguments or a constant', () => {
  const { d, audit } = auditFixture('P1');
  assert.throws(audit, /physics axiom/);
  d.inputs = ['A1'];
  assert.throws(audit, /physics axiom/);
  d.arguments = ['A1'];
  assert.deepEqual(audit().results.result.arguments, ['A1']);
  d.arguments = [];
  d.inputs = ['C9'];
  assert.deepEqual(audit().results.result.inputs, ['C9']);
});

test('a linked mathematical step has to occur in the proof, even through a helper', () => {
  const { d, n, decls, audit } = auditFixture('P1');
  const step = 'math/One:step', helper = 'physics/Two:helper';
  d.inputs = d.arguments = ['A1'];
  n.mathSteps = [['A sharp bound', step]];
  decls[step] = { kind: 'theorem', logicalAxioms: [], uses: [] };
  decls[helper] = { uses: [step] };
  d.stmt = [step];
  assert.throws(audit, /Invalid mathematical step/);
  d.uses = [helper];
  assert.deepEqual(audit().results.result.inputs, ['A1']);
  decls[step].inputs = ['A1'];
  assert.throws(audit, /Invalid mathematical step/);
  decls[step].inputs = [];
  decls[step].private = true;
  assert.throws(audit, /Invalid mathematical step/);
});

test('a source witness must begin at the selected proof and end at its registered source', () => {
  const { d, n, ref, decls } = auditFixture('P1');
  d.inputs = ['C1'];
  const source = { k: 'constant', id: 'c1', code: 'C1', lean: ['physics/Constants:value'] };
  const graph = () => proofGraph([source, n], decls);
  assert.throws(graph, /Missing source witness/);
  d.paths = { C1: ['other', source.lean[0]] };
  assert.throws(graph, /Missing source witness/);
  d.paths.C1 = [ref, 'other'];
  assert.throws(graph, /Missing source witness/);
  d.paths.C1 = [ref, 'helper', source.lean[0]];
  assert.equal(graph()['c1>result'].kind, 'numerical');
});

test('the map, status and searchable catalogue agree on every named proof and input', () => {
  const { MAP_NODES: nodes, MAP_THEOREM_AUDIT: a, MAP_THEOREMS: rows, MAP_LEAN: lean, MAP_STATUS: s } =
    loadMap('formal', 'catalogue-data', 'status-data');
  assert.deepEqual([...a.standard], STANDARD);
  assert.deepEqual([...s.proofAudit.standard], STANDARD);
  assert.equal(a.snapshot, s.proofAudit.snapshot);
  assert.equal(a.snapshot, lean.snapshot);
  if (a.snapshot) assert.match(a.snapshot, /^[0-9a-f]{40}$/);
  assert.equal(a.logical.length, rows.length);
  assert.equal(lean.theorems, rows.length);
  assert.ok(lean.checked >= rows.length);
  assert.match(a.logical, /^[0-7]+$/);
  const tags = new Set(nodes.filter(n => ['ax', 'constant'].includes(n.k)).map(n => n.code));
  const selected = new Map(nodes.filter(n => n.k === 'pr').map(n => [n.mainProof, n]));
  assert.equal(selected.size, Object.keys(s.proofAudit.results).length);
  const known = new Set(rows.map(row => row[0]));
  for (const [ref, { direct, via }] of Object.entries(a.numbered)) {
    assert.ok(known.has(ref) && ref.startsWith('physics/'), ref);
    const inputs = [...direct, ...via];
    assert.ok(inputs.length && new Set(inputs).size === inputs.length, ref);
    for (const t of inputs) {
      if (t.startsWith('E')) {
        assert.ok(a.conditions[t].line > 0 && a.conditions[t].title);
        assert.ok(!selected.has(ref), ref);
      } else assert.ok(tags.has(t), t);
    }
  }
  let named = 0;
  for (const [i, [ref, , distance, boxes]] of rows.entries()) {
    const n = selected.get(ref);
    assert.equal(distance === 0, !!n, ref);
    if (!n) continue;
    named++;
    const r = s.proofAudit.results[n.id];
    assert.deepEqual([...boxes], [n.id]);
    assert.equal(ref, r.proof);
    assert.equal(+a.logical[i], r.logical);
    const { direct = [], via = [] } = a.numbered[ref] || {};
    assert.deepEqual(new Set(r.arguments), new Set(direct), ref);
    assert.deepEqual(new Set(r.inputs), new Set([...direct, ...via]), ref);
    assert.deepEqual([...r.inputs], [...s.leanAxioms[n.id], ...s.constants[n.id]].map(k => k.toUpperCase()), ref);
    assert.equal(n.mathReview, n.code.startsWith('M') || n.solved);
    assert.equal(n.mathReview, r.inputs.length === 0);
    if (n.mathReview) assert.equal(r.inputs.length, 0);
    else assert.ok(r.arguments.some(t => t.startsWith('A')) || r.inputs.some(t => t.startsWith('C')));
  }
  assert.equal(named, selected.size);
});

test('the full proof graph keeps witnesses and removes only transitive body references', () => {
  const thm = (...uses) => ({ uses, logicalAxioms: [] });
  const decls = {
    A: thm(), B: { ...thm('A'), private: true }, C: thm('A'),
    D: thm('B', 'A', 'helper'), E: thm('D', 'B', 'A', 'C'),
    helper: { uses: ['C'] }, F: { ...thm(), stmt: ['E'] },
  };
  const { edges, removed } = fullProofGraph(decls);
  assert.equal(removed, 4);
  assert.equal(edges.size, 6);
  assert.deepEqual([...edges.get('D').values()], [['D', 'B'], ['D', 'helper', 'C']]);
  assert.deepEqual([...edges.get('E').keys()], ['D']);
  assert.equal(edges.get('F').size, 0);
  assert.deepEqual(decls.E.uses, ['D', 'B', 'A', 'C']);
  decls.A.uses.push('E');
  assert.throws(() => fullProofGraph(decls), /cycle/);
});
