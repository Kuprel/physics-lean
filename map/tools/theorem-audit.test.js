// Run with node --test map/tools/theorem-audit.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const { STANDARD, build } = require('../model');
const { proofInputs } = require('./axioms');
const { theoremIndex } = require('./catalogue');
const { theoremAudit, reviewDigest } = require('./theorem-audit');

function example() {
  const decl = (hyps = [], uses = [], logicalAxioms = [], kind = 'theorem') =>
    ({ kind, hyps, uses, stmt: [], line: 1, logicalAxioms });
  const decls = {
    'A:P': decl([], [], [], 'def'), 'A:Q': decl([], [], [], 'def'),
    'A:demo': decl(), 'A:wrapper': { ...decl([], [], [], 'def'), components: { 'A:Q': ['A:wrapper', 'A:Q'] } },
    'T:direct': decl(['A:P'], [], [STANDARD[0]]),
    'T:helper': decl([], ['T:direct', 'T:indirect'], [], 'def'),
    'T:indirect': decl([], ['T:helper'], [STANDARD[2]], 'lemma'),
    'T:both': decl(['A:wrapper'], ['T:indirect'], STANDARD),
    'T:again': decl(['A:P'], ['T:direct'], [STANDARD[0], STANDARD[1]]),
    'T:plain': { ...decl(['A:demo']), stmt: ['A:Q'] }
  };
  const nodes = [
    { id: 'a1-one', k: 'ax', lean: ['A:P', 'A:demo'] },
    { id: 'a26-end', k: 'ax', lean: ['A:Q'] },
    { id: 'conditional', k: 'pr', lean: ['T:direct', 'T:indirect'] },
    { id: 'plain', k: 'pr', t: 'An identity', lean: ['T:plain'] }
  ];
  const index = theoremIndex(nodes, decls);
  const sources = { 'FromAxioms/A.lean': 'a', 'FromAxioms/T.lean': 't' };
  const audit = () => theoremAudit(nodes, decls, index, sources);
  const model = (status = {}, edges = [], links = {}) => build({ nodes, status: {
    leanAxioms: { conditional: ['a1-one'], plain: [] }, proofAudit: audit(), ...status
  }, links, layout: { compute: () => ({ edges }) } });
  return { nodes, index, decls, sources, audit, model };
}

test('audit distinguishes exact logical subsets, direct premises, aliases and proof-only paths', () => {
  const { nodes, decls, index, audit } = example();
  const { logical, numbered, results } = audit();
  assert.equal(logical, '014730');
  assert.deepEqual(numbered, {
    'T:direct': { direct: ['A1'], via: [] },
    'T:indirect': { direct: [], via: ['A1'] },
    'T:both': { direct: ['A26'], via: ['A1'] },
    'T:again': { direct: ['A1'], via: [] }
  });
  assert.deepEqual(results.conditional, { count: 2, logical: 5 });
  assert.deepEqual(results.plain, { count: 1, logical: 0 });
  const trace = proofInputs(nodes, decls);
  for (const [ref] of index) {
    const { direct = [], via = [] } = numbered[ref] || {};
    const paths = Object.keys(trace({ mainProof: ref })).map(id => id.split('-')[0].toUpperCase());
    assert.deepEqual(new Set([...direct, ...via]), new Set(paths), ref);
  }
});

test('the generator refuses missing evidence and nonstandard logical axioms', () => {
  const { decls, audit } = example();
  delete decls['T:plain'].logicalAxioms;
  assert.throws(audit, /leanindex.*T:plain/);
  decls['T:plain'].logicalAxioms = ['sorryAx'];
  assert.throws(audit, /sorryAx.*T:plain/);
});

test('a premise supplied inside a proof keeps its path and is not a review', () => {
  const { decls, audit, model, nodes, sources } = example();
  nodes.push({ id: 'constructed', k: 'pr', lean: ['T:indirect'], mathReview: { note: 'Example.' } });
  nodes.at(-1).mathReview.digest = reviewDigest(nodes.at(-1), decls, sources);
  assert.equal(audit().numbered['T:indirect'].noProjectInputs, undefined);
  decls['T:indirect'].noProjectInputs = true;
  const { numbered, results } = audit();
  assert.deepEqual(numbered['T:indirect'], { direct: [], via: ['A1'], noProjectInputs: true });
  assert.equal(results.constructed.review, undefined);
  assert.equal(model().info.constructed.proofStatus, 'pr');
});

test('only a current review can turn a proof with no numbered premises green', () => {
  const { nodes, decls, sources, audit, model } = example();
  const plain = nodes.at(-1);
  assert.equal(model().info.plain.proofStatus, 'pr');
  plain.mathReview = { note: 'Only ordinary mathematical parameters.', digest: reviewDigest(plain, decls, sources) };
  assert.equal(model().info.plain.proofStatus, 'standard');
  assert.equal(model().counts.standard, 1);
  plain.t = 'A stronger claim';
  assert.equal(model().info.plain.proofStatus, 'pr');
  plain.t = 'An identity';
  sources['FromAxioms/A.lean'] = 'updated';
  assert.equal(model().info.plain.proofStatus, 'pr');
  plain.lean.push('T:direct');
  plain.mathReview.digest = reviewDigest(plain, decls, sources);
  assert.equal(audit().results.plain.review, undefined);
});

test('blue requires a verified result, a numbered premise and checked map inputs', () => {
  const { model, audit, nodes } = example();
  const color = (...args) => model(...args).info.conditional.proofStatus;
  assert.equal(color(), 'strict');
  assert.equal(color({ proofAudit: null }), 'pr');
  assert.equal(color({ proofAudit: { ...audit(), standard: ['extra'] } }), 'pr');
  assert.equal(color({ proofAudit: { ...audit(), results: { conditional: { logical: 8, count: 1 } } } }), 'pr');
  assert.equal(color({ leanAxioms: {} }), 'pr');
  assert.equal(color({ leanAxioms: { conditional: ['unknown'] } }), 'pr');
  nodes.push({ id: 'a27-extra', k: 'ax', lean: [] });
  assert.equal(color({ leanAxioms: { conditional: ['a1-one', 'a27-extra'] } }), 'pr');
  assert.equal(color({}, [{ from: 'plain', to: 'conditional' }]), 'pr');
  nodes.push({ id: 'model', k: 'as', lean: [] });
  assert.equal(color({}, [{ from: 'model', to: 'conditional' }],
    { 'model>conditional': { kind: 'premise', path: ['T:direct', 'A:P'] } }), 'pr');
});

test('one gray input propagates through the whole proof chain, including numbered results', () => {
  const { nodes, model, decls, sources } = example();
  const plain = nodes.at(-1);
  nodes.unshift({ id: 'indirect', k: 'pr', lean: ['T:indirect'] });
  const edges = [{ from: 'plain', to: 'conditional' }, { from: 'conditional', to: 'indirect' }];
  const links = {
    'plain>conditional': { kind: 'proof', path: ['T:direct', 'T:plain'] },
    'conditional>indirect': { kind: 'proof', path: ['T:indirect', 'T:direct'] }
  };
  const chain = () => model({ leanAxioms: {
    plain: [], conditional: ['a1-one'], indirect: ['a1-one']
  } }, edges, links).info;
  const blocked = chain();
  assert.equal(blocked.conditional.proofStatus, 'pr');
  assert.equal(blocked.indirect.proofStatus, 'pr');
  assert.deepEqual(blocked.indirect.grayInputs, ['plain']);
  plain.mathReview = { note: 'Ordinary parameters.', digest: reviewDigest(plain, decls, sources) };
  const cleared = chain();
  assert.equal(cleared.plain.proofStatus, 'standard');
  assert.equal(cleared.conditional.proofStatus, 'strict');
  assert.equal(cleared.indirect.proofStatus, 'strict');
});

test('the published catalogue and the map agree on every listed proof and A1–A26 path', () => {
  const context = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'catalogue-data', 'status-data']) {
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), context);
  }
  const { MAP_NODES: nodes, MAP_STATUS: status, MAP_LINKS: links,
    MAP_THEOREMS: index, MAP_THEOREM_AUDIT: audit } = context.window;
  assert.deepEqual([...audit.standard], STANDARD);
  assert.deepEqual([...status.proofAudit.standard], STANDARD);
  assert.equal(audit.snapshot, status.proofAudit.snapshot);
  if (audit.snapshot) assert.match(audit.snapshot, /^[a-f0-9]{40}$/);
  assert.match(audit.logical, audit.snapshot ? /^[0-7?]+$/ : /^[0-7]+$/);
  assert.equal(audit.logical.length, index.length);
  const masks = new Map(index.map(([ref], i) => [ref, audit.logical[i] === '?' ? null : +audit.logical[i]]));
  assert.equal(masks.size, index.length);
  const label = id => id.split('-')[0].toUpperCase();
  const model = build({ nodes, links, status, layout: require('../layout') });
  const labels = new Set(model.axioms.map(n => label(n.id)));
  assert.deepEqual(labels, new Set(Array.from({ length: 26 }, (_, i) => 'A' + (i + 1))));
  const numbered = new Map();
  for (const [ref, { direct, via, noProjectInputs }] of Object.entries(audit.numbered)) {
    assert.ok(masks.has(ref), ref);
    const all = [...direct, ...via];
    assert.ok(all.length > 0 && all.every(a => labels.has(a)), ref);
    assert.equal(new Set(all).size, all.length, ref);
    if (noProjectInputs) assert.equal(direct.length, 0, ref);
    numbered.set(ref, all);
  }
  assert.equal(Object.keys(status.proofAudit.results).length, model.results.length);
  for (const n of model.results) {
    const listed = n.lean.filter(ref => masks.has(ref));
    const result = status.proofAudit.results[n.id];
    assert.ok(listed.length, n.id);
    assert.equal(result.count, listed.length, n.id);
    assert.equal(result.logical, listed.some(ref => masks.get(ref) === null) ? null :
      listed.reduce((m, ref) => m | masks.get(ref), 0), n.id);
    const roots = n.mainProof ? [n.mainProof] : listed;
    const hits = new Set(roots.flatMap(ref => numbered.get(ref) || []));
    assert.deepEqual(new Set(status.leanAxioms[n.id].map(label)), hits, n.id);
    const info = model.info[n.id];
    if (info.strict) assert.equal(info.proofStatus, info.grayInputs.length ? 'pr' : 'strict', n.id);
    if (info.proofStatus === 'strict') {
      assert.ok(hits.size > 0, n.id);
      assert.ok([...info.ancestors].some(id => model.byId[id].k === 'ax'), n.id);
    }
    if (info.proofStatus !== 'pr') for (const id of info.ancestors) {
      assert.ok(['logic', 'ax', 'standard', 'strict'].includes(model.info[id].proofStatus), n.id + ' depends on ' + id);
    }
    if (info.proofStatus === 'standard') {
      assert.ok(info.ancestors.has('lean-axioms'), n.id);
      assert.ok([...info.ancestors].every(id => ['logic', 'standard'].includes(model.info[id].proofStatus)), n.id);
      assert.ok(result.review && listed.every(ref => !numbered.has(ref)), n.id);
    }
  }
});
