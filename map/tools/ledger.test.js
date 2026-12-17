// Run with node --test map/tools/ledger.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), vm = require('node:vm'), path = require('node:path');
const { build } = require('../model');

test('every unproven map link has one column and a cell at its destination', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_NODES: nodes, MAP_LINKS: links } = ctx.window;
  const m = build({ nodes, links, layout: require('../layout') });
  const { columns, rows } = m.ledger();
  const keys = new Set(columns.map(d => d.key));
  const ids = id => new Set(m.info[id].debts.map(d => d.id));
  const sheets = ids('light-sheet-record-bound'), capture = ids('capture-record-bound');
  assert.deepEqual(ids('conditional-area-bound'), new Set([...sheets].filter(id => capture.has(id))));
  const alternatives = ['light-sheet-record-bound', 'capture-record-bound']
    .flatMap(id => m.info[id].someRoutes.map(d => d.id));
  assert.deepEqual(new Set(m.info['conditional-area-bound'].someRoutes.map(d => d.id)),
    new Set([...sheets, ...capture, ...alternatives].filter(id => !ids('conditional-area-bound').has(id))));
  for (const id of ['localized-record', 'closed-entropy-current']) {
    assert.ok(!sheets.has('given-' + id) && !capture.has('given-' + id), id);
    assert.ok(m.info['light-sheet-record-crossing'].ancestors.has(id), id);
  }
  assert.ok(!capture.has('given-fixed-area-capture'));
  assert.ok(m.info['capture-record-bound'].ancestors.has('fixed-area-capture'));
  assert.ok(!capture.has('given-capture-heat-bound') && m.info['capture-heat-bound'].strict);
  assert.ok(m.unproven.every(e => m.byId[e.from].k !== 'op' && m.byId[e.to].k !== 'op'));
  assert.ok(rows.every(r => r.n.k !== 'op'));
  assert.equal(keys.size, columns.length);
  const byId = new Map(rows.map(r => [r.n.id, r]));
  assert.equal(byId.size, rows.length);
  for (const e of m.edges) {
    const key = 'arrow:' + e.key, ev = links[e.key];
    const checked = ev?.kind === 'logical' ? m.byId[e.from].k === 'logic' &&
      (Array.isArray(ev.axioms) || /^[a-f0-9]{40}$/.test(ev.snapshot)) :
      ['proof', 'premise'].includes(ev?.kind) && ev.path?.length >= 2;
    assert.equal(keys.has(key), !checked, e.key);
    if (checked) continue;
    const row = byId.get(e.to);
    assert.ok(row, e.to);
    assert.equal([...row.marks, ...row.some].filter(d => d.key === key).length, 1, key);
  }
  for (const n of nodes.filter(n => n.k === 'as')) assert.ok(keys.has('box:' + n.id), n.id);
  for (const n of nodes.filter(n => n.k === 'ci')) {
    assert.ok(byId.has(n.id), n.id);
    assert.equal(byId.get(n.id).done, false);
    assert.ok(keys.has('box:' + n.id), n.id);
  }
  for (const d of columns) assert.ok(rows.some(r => r.marks.includes(d) || r.some.includes(d)), d.key);
  assert.equal(rows.filter(r => r.n.k === 'pr').length, m.counts.results);
  assert.equal(rows.filter(r => r.done).length, m.counts.strict);
});

test('the original citation links retain their checked theorem pairs after promotion', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_DECLS: decls } = ctx.window;
  const byId = new Map(nodes.map(n => [n.id, n]));
  const suite = fs.readFileSync(path.join(__dirname, '../../lean/CheckCitedLinks.lean'), 'utf8');
  const pairs = new Map();
  for (const [, key, a, b] of suite.matchAll(/\("([\w>-]+)",\s*``([\w.]+),\s*``([\w.]+)\)/g))
    pairs.set(key, [a, b]);
  assert.ok(pairs.size);
  for (const [key, evidence] of Object.entries(links)) {
    const [from, to] = key.split('>').map(id => byId.get(id));
    if (!pairs.has(key) && from.k !== 'ci' && to.k !== 'ci') continue;
    const [source, target] = to.via[from.id];
    assert.deepEqual(pairs.get(key), [source, target].map(ref => ref.replace(':', '.')), key);
    pairs.delete(key);
    assert.equal(evidence.kind, 'proof', key);
    assert.ok(evidence.path.length >= 2 && evidence.callers.includes(target), key);
    assert.equal(evidence.path[0], target, key);
    assert.equal(evidence.path.at(-1), source, key);
    assert.ok(from.lean.includes(source) && to.lean.includes(target), key);
    for (const name of [source, target]) assert.ok(['theorem', 'lemma'].includes(decls[name].kind), name);
  }
  assert.deepEqual([...pairs.keys()], [], 'Lean dependency checks missing from the map');
});

test('the new Lean results have proof rows and retain the physical inputs they still use', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_DECLS: decls, MAP_STATUS: status } = ctx.window;
  const m = build({ nodes, links, status, layout: require('../layout') });
  const { rows, columns } = m.ledger();
  for (const [id, ref] of Object.entries({
    'general-spin-statistics': 'PulseStatistics:general_spin_statistics',
    'gauge-anomaly-cancellation': 'TorusReadings:cancellation',
    'regulated-anomaly-tests': 'ChiralMeasure:gauge_anomaly_cancellation',
    'leading-gravity-matter-action': 'IntensityAction:leading',
    'light-sheet-record-crossing': 'RecordCrossing:FromAxioms.Spacelike.Sweep.Record.crosses',
    'radiation-entropy-flux-bounds': 'RadiationSheet:FromAxioms.RadiationFluid.Cut.conditions',
    'curved-spacetime-maxwell': 'LocalInertial:extension',
    'free-propagator-limits': 'SpacetimePropagators:photon_source',
    'electroweak-masses-and-mixing': 'BrokenFamily:ckm',
    'weak-doublet-charges': 'InvisibleMixing:inclusive',
    'laboratory-vacuum-reconstruction': 'LocalVacuum:cyclicity',
    'cardy-btz-entropy': 'BTZCount:horizon',
    'boundary-stress-to-metric': 'BrownYork:limit',
    'light-sheet-regularity': 'MetricLightSheets:Arc.exists_extension',
    'light-sheet-entropy-bound': 'EinsteinSheet:integrated_from_generators',
    'bekenstein-bound': 'BekensteinMass:isolated_body',
    'black-hole-area-entropy': 'PalatiniDensity:black_hole_area_entropy'
  })) {
    const n = m.byId[id];
    assert.equal(n.k, 'pr', id);
    assert.ok(n.lean.includes(ref) && decls[ref].kind === 'theorem', ref);
    assert.equal(rows.filter(r => r.n.id === id).length, 1, id);
    assert.ok(!columns.some(c => c.id === id), id);
  }
  // The local solution and the integral for an already specified family
  // of arcs use the same extension theorem.
  const extension = 'MetricLightSheets:Arc.exists_extension';
  assert.equal(m.byId['light-sheet-regularity'].mainProof, 'LocalGenerators:light_sheet');
  assert.ok(m.byId['light-sheet-regularity'].lean.includes(extension));
  for (const [from, to, endpoint] of [
    ['gauge-anomaly-cancellation', 'leading-gravity-matter-action', 'PolarizationRates:charges'],
    ['light-sheet-regularity', 'light-sheet-entropy-bound', extension]
  ]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], m.byId[to].mainProof);
    assert.equal(link.path.at(-1), endpoint || m.byId[from].mainProof);
  }
  for (const id of ['observer-energy-positivity', 'positive-energy-spectrum', 'positive-energy-classification']) {
    assert.equal(m.info[id].strict, true, id);
    assert.ok(m.info[id].ancestors.has('a22-energy-lower-bound'));
    assert.deepEqual(m.info[id].debts, []);
  }
  for (const id of ['modular-spectrum', 'cardy-btz-entropy']) {
    assert.ok(m.info[id].ancestors.has('a19-local-relativity'));
    assert.deepEqual(m.info[id].debts, []);
  }
  assert.ok(m.info['modular-spectrum'].strict);
  assert.ok(m.info['convergent-local-expansion'].strict);
  assert.ok(m.info['action-symmetries'].strict);
  assert.ok(m.info['collider-response-scale'].strict);
  assert.ok(m.info['interacting-field-model'].strict, 'interacting-field-model');
  assert.ok(m.info['spacelike-field-tests'].strict, 'spacelike-field-tests');
  assert.ok(m.info['paired-field-access'].strict, 'paired-field-access');
  assert.ok(m.info['stationary-horizon-correlator'].strict, 'stationary-horizon-correlator');
  assert.ok(m.info['hawking-temperature'].strict);
  assert.ok(m.info['scalar-wedge-vacuum'].strict, 'scalar-wedge-vacuum');
  assert.ok(m.info['free-field-modes'].strict, 'free-field-modes');
  assert.ok(m.info['convergent-laboratory-data'].strict, 'convergent-laboratory-data');
  assert.ok(m.info['history-translation-spectra'].strict, 'history-translation-spectra');
  assert.ok(m.info['laboratory-vacuum-reconstruction'].strict);
  assert.ok(m.info['free-spin-statistics'].strict);
  assert.ok(m.info['stationary-horizon-geometry'].strict, 'stationary-horizon-geometry');
  assert.ok(m.info['gas-sheet-controls'].strict, 'gas-sheet-controls');
  assert.ok(m.info['electroweak-parameters'].strict, 'electroweak-parameters');
  assert.ok(m.info['neutral-decay-model'].strict, 'neutral-decay-model');
  assert.ok(m.info['ryu-takayanagi'].strict, 'ryu-takayanagi');
  assert.ok(m.info['chiral-measure-invariance'].strict, 'chiral-measure-invariance');
  assert.ok(m.info['chiral-flux-balance'].strict, 'chiral-flux-balance');
  assert.ok(m.info['frame-detector-sources'].strict, 'frame-detector-sources');
  assert.ok(m.info['radiation-background'].strict, 'radiation-background');
  assert.ok(m.info['jacobson-heat-law'].strict, 'jacobson-heat-law');
  assert.ok(m.info['radiation-profile'].strict, 'radiation-profile');
  assert.ok(m.info['radiation-cut'].strict, 'radiation-cut');
  assert.ok(m.info['boltzmann-equation'].strict, 'boltzmann-equation');
  assert.ok(m.info['leading-gravity-matter-action'].ancestors.has('action-symmetries'));
  assert.deepEqual(m.info['leading-gravity-matter-action'].debts, []);
  assert.ok(m.info['leading-gravity-matter-action'].hasFoundation);
  assert.ok(m.info['localized-record'].strict);
  assert.ok(m.info['closed-entropy-current'].strict);
  assert.ok(m.info['light-sheet-record-crossing'].strict);
  const bound = m.info['bekenstein-bound'];
  const exchange = m.info['general-spin-statistics'];
  for (const id of ['laboratory-vacuum-reconstruction', 'interacting-field-model',
    'paired-field-access', 'spacelike-field-tests']) assert.ok(exchange.ancestors.has(id), id);
  assert.deepEqual(exchange.debts, m.info['free-spin-statistics'].debts);
  assert.equal(exchange.strict, m.info['free-spin-statistics'].strict);
  assert.ok(m.info['gauge-anomaly-cancellation'].strict);
  for (const input of ['chiral-measure-invariance', 'chiral-flux-balance', 'frame-detector-sources'])
    assert.ok(m.info['regulated-anomaly-tests'].ancestors.has(input), input);
  assert.deepEqual(m.info['regulated-anomaly-tests'].debts, []);
  assert.ok(m.info['light-sheet-entropy-bound'].ancestors.has('radiation-profile'));
  assert.deepEqual(m.info['radiation-entropy-flux-bounds'].debts, []);
  assert.ok(bound.hasFoundation);
  assert.deepEqual(bound.debts, []);
  assert.equal(bound.strict, bound.someRoutes.length === 0);
  for (const id of ['opposing-light-sheets', 'isolated-rest-frame-slab']) {
    assert.ok(m.info[id].strict);
    assert.ok(bound.ancestors.has(id));
  }
  assert.ok(bound.ancestors.has('light-sheet-regularity') && bound.ancestors.has('entropy-flux-bounds'));
  assert.ok(m.info['entropy-flux-bounds'].strict);
  assert.ok(m.info['entropy-flux-bounds'].ancestors.has('a19-local-relativity'));
  const wald = m.info['black-hole-area-entropy'];
  assert.deepEqual(wald.debts, []);
  assert.ok(wald.ancestors.has('stationary-horizon-geometry'));
  assert.ok(wald.hasFoundation);
  assert.ok(!wald.someRoutes.some(d => d.id === 'given-opposing-light-sheets'));
  assert.ok(!wald.someRoutes.some(d => d.id === 'given-horizon-thermometry'));
  assert.ok(m.info['horizon-thermometry'].strict);
  assert.ok(m.info['horizon-temperature'].strict);
  assert.equal(wald.strict, wald.someRoutes.length === 0);
});

function fixture(kinds, links) {
  const nodes = Object.entries(kinds).map(([id, k]) => ({ id, k, t: id, alternatives: id === 'either' }));
  const edges = Object.keys(links).map(k => {
    const [from, to] = k.split('>');
    return { from, to };
  });
  return build({ nodes, links, layout: { compute: () => ({ edges }) } });
}

test('a checked use of a cited claim keeps its input column without an arrow gap', () => {
  const m = fixture({ a: 'pr', c: 'ci', b: 'pr' }, {
    'a>c': { kind: 'proof', path: ['C', 'A'] },
    'c>b': { kind: 'proof', path: ['B', 'C'] }
  });
  assert.equal(m.unproven.length, 0);
  const { columns, rows } = m.ledger();
  assert.deepEqual(columns.map(d => d.key), ['box:c']);
  assert.deepEqual(rows.map(r => r.n.id), ['a', 'c', 'b']);
  assert.deepEqual(rows[2].marks.map(d => d.key), ['box:c']);
  assert.equal(rows[2].done, false);
});

test('an optional citation blocks the numbered-premise classification downstream', () => {
  const m = fixture({ ax: 'ax', x: 'pr', source: 'ci', y: 'pr', either: 'pr', z: 'pr', q: 'op' }, {
    'ax>x': { kind: 'premise', path: ['X', 'A'] },
    'source>y': { kind: 'cited' },
    'x>either': { kind: 'proof', path: ['E', 'X'] },
    'y>either': { kind: 'proof', path: ['E', 'Y'] },
    'either>z': { kind: 'proof', path: ['Z', 'E'] },
    'z>q': { kind: 'open' }
  });
  const rows = new Map(m.ledger().rows.map(r => [r.n.id, r]));
  assert.deepEqual(m.info.y.debts.map(d => d.key), ['box:source']);
  assert.deepEqual(rows.get('y').marks.map(d => d.key), ['box:source', 'arrow:source>y']);
  for (const id of ['either', 'z']) {
    const row = rows.get(id);
    assert.equal(row.done, false);
    assert.deepEqual(row.marks, []);
    assert.deepEqual(row.some.map(d => d.key), ['box:source', 'arrow:source>y']);
  }
  assert.equal(rows.get('q').done, false);
  assert.deepEqual(rows.get('q').marks.map(d => d.key), ['arrow:z>q']);
});

test('missing evidence, context and unmatched premises each retain a distinct column', () => {
  const m = fixture({ a: 'ax', b: 'as', c: 'pr', d: 'pr', e: 'pr', f: 'pr', end: 'pr' }, {
    'a>end': { kind: 'premise', path: [] },
    'b>end': { kind: 'premise', path: ['End', 'B'] },
    'c>end': { kind: 'proof', path: ['End'] },
    'd>end': { kind: 'context' },
    'e>end': { kind: 'missing' },
    'f>end': undefined
  });
  const r = m.ledger().rows.find(r => r.n.id === 'end');
  assert.equal(r.done, false);
  assert.deepEqual(r.marks.filter(d => !d.edge).map(d => d.id), ['b']);
  assert.deepEqual(Object.fromEntries(r.marks.filter(d => d.edge).map(d => [d.edge.from, d.sub])),
    { a: 'unmatched', c: 'missing', d: 'context', e: 'missing', f: 'unknown' });
});

test('a numbered premise can be reached through a helper without incoming map arrows', () => {
  const nodes = [
    ['a', 'ax'], ['s', 'ax'], ['axiomatic', 'pr'], ['leaf', 'pr'], ['secondOnly', 'pr'],
    ['good', 'pr'], ['citation', 'ci'], ['given', 'as'], ['open', 'op'], ['optional', 'pr'],
    ['withHelper', 'pr'], ['later', 'pr'], ['assumed', 'pr'], ['incomplete', 'pr'], ['unrelated', 'pr'],
    ['noArrow', 'pr'], ['missingLink', 'pr'], ['badRoot', 'pr'], ['withCitation', 'pr']
  ].map(([id, k]) => ({id, k, t: id, alternatives: id === 'optional'}));
  const links = {};
  for (const [from, to] of [['a', 'axiomatic'], ['s', 'secondOnly'], ['s', 'good'], ['given', 'assumed'],
    ['axiomatic', 'good'], ['good', 'optional'], ['citation', 'optional'], ['optional', 'later'],
    ['good', 'withHelper'], ['leaf', 'withHelper'], ['good', 'assumed'], ['good', 'incomplete'], ['open', 'incomplete'],
    ['good', 'unrelated'], ['leaf', 'missingLink'], ['secondOnly', 'withCitation'], ['citation', 'withCitation']]) {
    const kind = ['a', 's', 'given'].includes(from) ? 'premise' : 'proof';
    links[from + '>' + to] = { kind, path: [to, from] };
  }
  links['leaf>missingLink'].path = [];
  const edges = Object.keys(links).map(key => {
    const [from, to] = key.split('>');
    return { from, to };
  });
  const leanAxioms = Object.fromEntries(nodes.filter(n => n.k === 'pr').map(n => [n.id, ['a']]));
  leanAxioms.leaf = [];
  leanAxioms.secondOnly = ['s'];
  leanAxioms.badRoot = ['s', 'given'];
  leanAxioms.withCitation = ['s'];
  leanAxioms.unrelated = [];
  const m = build({ nodes, links, status: { leanAxioms }, layout: { compute: () => ({ edges }) } });
  assert.deepEqual(m.ledger().rows.filter(r => r.done).map(r => r.n.id), ['axiomatic', 'secondOnly', 'good', 'withHelper', 'noArrow']);
  assert.deepEqual(m.debts.find(d => d.id === 'given').frees, ['assumed']);
  assert.equal(m.info.optional.someRoutes[0].id, 'citation');
  assert.equal(m.info.later.strict, false);
});

test('axiom evidence uses hypotheses in compiled proofs and respects the selected theorem', () => {
  const theorem = (uses = [], hyps = [], stmt = hyps) => ({kind: 'theorem', uses, hyps, stmt});
  const decls = {
    A: {kind: 'def', uses: []}, S: {kind: 'structure', uses: []},
    example: theorem(), usesA: theorem([], ['A']), helper: theorem(['usesA']),
    derived: theorem(['helper']), mentionsA: theorem(['A'], [], ['A', 'usesA']),
    usesExample: theorem(['example']), secondOnly: theorem([], [], ['S'])
  };
  const trace = require('./axioms').proofInputs([
    {id: 'a', k: 'ax', lean: ['A', 'example']}, {id: 's', k: 'ax', lean: ['S']}
  ], decls);
  assert.deepEqual(trace({lean: ['derived']}), {a: ['derived', 'helper', 'usesA', 'A']});
  assert.deepEqual(trace({lean: ['mentionsA', 'usesExample', 'A']}), {});
  assert.deepEqual(trace({lean: ['usesA', 'secondOnly'], mainProof: 'secondOnly'}), {});
});

test('the finite clock proof uses A19 and keeps general translations separate', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: status } = ctx.window;
  const m = build({ nodes, links, status, layout: require('../layout') });
  const proof = 'SchrodingerEvolution:FromAxioms.FiniteData.schrodinger_evolution';
  const clock = 'FiniteClock:FromAxioms.FiniteData.finite_clock_law';
  const clause = 'FiniteClock:FromAxioms.SourceNode.A19.finiteClock';
  const finite = 'schrodinger-evolution', general = 'stationary-time-law';
  assert.equal(m.byId[finite].mainProof, proof);
  assert.equal(m.byId['finite-clock-law'].mainProof, clock);
  assert.deepEqual(new Set(m.info['finite-clock-law'].leanAxioms),
    new Set(['a1-preparation-mixtures', 'a9-local-tomography', 'a19-local-relativity']));
  for (const id of ['finite-clock-law', finite, 'continuous-unitary-lift']) {
    assert.ok(m.info[id].strict, id);
    assert.ok(m.ledger().rows.find(row => row.n.id === id).done, id);
    assert.equal(m.info[id].axiomPaths['a19-local-relativity'].at(-1), clause);
    assert.ok(!m.info[id].ancestors.has(general));
  }
  assert.deepEqual(new Set(m.info[finite].leanAxioms), new Set(m.axioms.slice(0, 19).map(n => n.id)));
  assert.equal(links['finite-clock-law>' + finite].path.at(-1), clock);
  assert.equal(links['finite-quantum-reconstruction>' + finite].path.at(-1),
    m.byId['finite-quantum-reconstruction'].mainProof);
  assert.equal(links[finite + '>continuous-unitary-lift'].path.at(-1), proof);
  for (const id of ['stone-generator', 'joint-momentum-measure'])
    assert.ok(m.info[id].ancestors.has(general));
  assert.equal(m.info['stone-generator'].strict, true);
  assert.equal(m.info['joint-momentum-measure'].strict, false);
  assert.equal(links[general + '>stone-generator'].path.at(-1), m.byId[general].mainProof);
  assert.equal(links[general + '>joint-momentum-measure'].suppliedBy, m.byId[general].mainProof);
});

test('all results traced to numbered premises agree with Status', () => {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: status } = ctx.window;
  const m = build({ nodes, links, status, layout: require('../layout') });
  const numbered = m.ledger().rows.filter(r => r.done);
  assert.ok(numbered.length && numbered.length < m.results.length);
  for (const { n, marks, some } of numbered) {
    const i = m.info[n.id];
    assert.equal(n.k, 'pr');
    assert.ok(i.strict && !marks.length && !some.length, n.id);
    assert.ok(i.leanAxioms.length && i.leanAxioms.every(id => m.byId[id].k === 'ax'), n.id);
    for (const ax of i.leanAxioms) {
      const path = i.axiomPaths[ax];
      assert.ok(path.length >= 2 && n.lean.includes(path[0]), n.id);
      if (n.mainProof) assert.equal(path[0], n.mainProof);
      assert.ok(m.byId[ax].lean.includes(path.at(-1)), ax);
    }
    for (const id of [n.id, ...i.ancestors]) {
      if (['ax', 'logic'].includes(m.byId[id].k)) continue;
      assert.equal(m.byId[id].k, 'pr', id);
      for (const e of m.up[id] || []) {
        if (e.kind === 'logical') assert.equal(m.byId[e.from].k, 'logic', e.key);
        else assert.ok(['proof', 'premise'].includes(e.kind) && e.path?.length >= 2, e.key);
      }
    }
  }
  const registers = m.info['shared-qubit-registers'];
  assert.ok(registers.strict);
  assert.ok(registers.ancestors.has('register-calibration'));
  for (const id of ['a6-joint-readout', 'a13-idle-extension', 'a14-pair-access'])
    assert.ok(registers.leanAxioms.includes(id), id);
  const quantum = m.info['finite-quantum-reconstruction'];
  assert.ok(quantum.strict);
  assert.equal(m.byId['finite-quantum-reconstruction'].mainProof,
    'FiniteSources:FromAxioms.FiniteData.finite_quantum_reconstruction');
  assert.deepEqual(new Set(quantum.leanAxioms), new Set(m.axioms.slice(0, 18).map(n => n.id)));
  assert.ok(quantum.ancestors.has('rotation-weight-planes'));
  for (const id of quantum.ancestors) assert.notEqual(m.byId[id].k, 'as', id);
  const turns = ['rotation-weight-planes', 'transitive-sphere-actions', 'pole-stabilizers'];
  const proofs = ['bit_weights', 'sphere_groups', 'pole_stabilizers', 'measured_pair_bound']
    .map(name => 'ObservedTurns:FromAxioms.FiniteData.' + name);
  const turnInputs = new Set([1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18]
    .map(i => m.axioms[i - 1].id));
  for (const [i, id] of turns.entries()) {
    assert.ok(m.info[id].strict && numbered.some(row => row.n.id === id), id);
    assert.deepEqual(new Set(m.info[id].leanAxioms), turnInputs, id);
    assert.equal(m.byId[id].mainProof, proofs[i]);
    for (const before of ['bit-dimension-count', 'pure-state-reachability', 'a11-continuous-reversibility'])
      assert.ok(m.info[id].ancestors.has(before), id);
    for (const after of ['interacting-bit-dimension-bound', 'three-dimensional-bit-ball',
      'finite-quantum-reconstruction']) assert.ok(!m.info[id].ancestors.has(after), id);
    const child = turns[i + 1] || 'interacting-bit-dimension-bound';
    const link = links[id + '>' + child];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], proofs[i + 1]);
    assert.equal(link.path.at(-1), proofs[i]);
  }
  const symmetry = 'state-automorphisms';
  const pairProof = 'MeasuredSymmetries:FromAxioms.FiniteData.pair_automorphisms';
  assert.equal(m.byId[symmetry].mainProof, pairProof);
  assert.ok(m.info[symmetry].strict && numbered.some(row => row.n.id === symmetry));
  assert.deepEqual(new Set(m.info[symmetry].leanAxioms),
    new Set(m.info['pair-trace-rule'].leanAxioms));
  assert.ok(!m.info[symmetry].ancestors.has('finite-quantum-reconstruction'));
  assert.ok(!m.info[symmetry].leanAxioms.includes('a14-pair-access'));
  for (const edge of m.up[symmetry]) assert.equal(edge.path[0], pairProof, edge.key);
  const pairPath = links['swap-cnot>' + symmetry].path;
  assert.ok(pairPath.includes(m.byId['pair-trace-rule'].mainProof));
  assert.ok(pairPath.includes('PairFromModel:pair_of_coordinates'));
  for (const after of ['two-qubit-reversible-group', 'qubit-register-reconstruction']) {
    const edge = links[symmetry + '>' + after];
    assert.equal(edge.kind, 'proof');
    assert.notEqual(edge.path.at(-1), pairProof);
  }
  assert.ok(m.byId['finite-quantum-reconstruction'].lean.includes(
    'MeasuredSymmetries:FromAxioms.FiniteData.finite_automorphisms'));
  const separation = m.info['state-separation'];
  assert.ok(separation.strict);
  assert.deepEqual(new Set(separation.leanAxioms.map(id => id.split('-')[0])),
    new Set(['a4','a5','a7','a8','a9']));
  for (const id of ['classical-bit-flip', 'rotational-symmetries', 'pure-state-sphere',
    'bit-state-ball', 'continuous-pole-flip', 'bit-ball-probabilities',
    'three-dimensional-bit-ball', 'bloch-ball-qubit', 'pair-trace-rule']) {
    assert.ok(m.info[id].strict, id);
    assert.ok(numbered.some(row => row.n.id === id), id);
    assert.ok(!m.info[id].ancestors.has('finite-quantum-reconstruction'), id);
  }
  const shape = m.info['bit-state-ball'];
  assert.equal(m.byId['bit-state-ball'].mainProof, 'BitBall:FromAxioms.FiniteData.bit_state_ball');
  assert.deepEqual(new Set(shape.leanAxioms.map(id => id.split('-')[0])),
    new Set(['a1','a4','a5','a6','a7','a8','a9','a10','a11','a12','a15','a16','a17','a18']));
  assert.ok(!shape.ancestors.has('three-dimensional-bit-ball'));
  const ball = m.up['bit-ball-probabilities'].find(e => e.from === 'bit-state-ball');
  assert.equal(ball.path[0], 'BitBall:FromAxioms.FiniteData.pole_tests');
  assert.equal(ball.path.at(-1), m.byId['bit-state-ball'].mainProof);
  assert.equal(ball.dotted, false);
  const pair = m.up['pair-trace-rule'].find(e => e.from === 'two-qubits');
  assert.equal(pair.path[0], 'FiniteQubit:FromAxioms.FiniteData.pair_trace_rule');
  assert.ok(pair.path.includes('OperationalOdds:pair_readings'));
  assert.equal(pair.path.at(-1), 'PairFromModel:pair_of_coordinates');
  assert.ok(m.edges.some(e => e.dotted && e.breaks.length > 0));
  for (const e of m.edges) for (const id of e.breaks)
    assert.ok(m.up[e.from].some(prev => prev.from === id && prev.path), e.key);
  for (let i = 1; i <= 18; i++) {
    const source = m.axioms.find(n => n.id.startsWith('a' + i + '-'));
    assert.ok(quantum.leanAxioms.includes(source.id), source.id);
    assert.equal(quantum.axiomPaths[source.id][0], m.byId['finite-quantum-reconstruction'].mainProof);
  }
  const inputs = new Set(nodes.filter(n => n.k === 'as').map(n => n.id));
  assert.deepEqual(new Set(m.ledger().columns.filter(c => inputs.has(c.id)).map(c => c.id)), inputs);
  const order = 'two-derivative-gravity', spin = 'spin-two-reciprocity', equation = 'linearized-einstein-equation';
  assert.equal(m.byId[order].k, 'pr');
  assert.ok(!m.ledger().columns.some(c => c.id === order));
  for (const id of [spin, equation]) {
    assert.equal(links[order + '>' + id].kind, 'proof');
    assert.ok(m.info[id].leanAxioms.includes('a22-energy-lower-bound'), id);
    assert.ok(m.info[id].strict && m.info[id].ancestors.has('regular-metric-response'), id);
    assert.ok(m.info[id].ancestors.has('wave-spectrum'), id);
  }
  assert.equal(links[spin + '>' + equation].kind, 'proof');
  assert.ok(m.byId[equation].lean.includes('MetricResponse:physical'));
  const kms = m.byId['kms-boundary-condition'];
  assert.equal(kms.mainProof, 'WedgeReadings:temperature');
  assert.ok(kms.lean.includes('BisognanoWichmann:temperature'));
  assert.ok(kms.lean.includes('BisognanoWichmann:all_observables'));
  assert.ok(!m.info[kms.id].ancestors.has('horizon-thermometry'));
  assert.ok(m.info[kms.id].ancestors.has('scalar-wedge-vacuum'));
  assert.ok(m.info[kms.id].strict);
  assert.deepEqual(m.info[kms.id].debts, []);
});

test('each source occupies its numbered place in two aligned rows', () => {
  const ctx = vm.createContext({window: {}});
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4'])
    vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
  const nodes = ctx.window.MAP_NODES.filter(n => n.k === 'ax');
  assert.equal(nodes.length, 26);
  for (let i = 0; i < nodes.length; i++) {
    assert.equal(nodes[i].r, 1 + Math.floor(i / 13));
    assert.equal(nodes[i].c, nodes[i % 13].c);
    assert.ok(nodes[i].id.startsWith('a' + (i+1) + '-'));
    assert.ok(nodes[i].lean[0].endsWith('A' + (i+1)));
  }
});
