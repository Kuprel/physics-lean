// Run with node --test map/tools/ids.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const { canonical, searchId, searchLink, resolve, former } = require('../ids');
const read = file => fs.readFileSync(path.join(__dirname, '..', '..', file), 'utf8');
const ctx = vm.createContext({ window: {} });
for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data', 'catalogue-data'])
  vm.runInContext(read('map/' + file + '.js'), ctx);
const { MAP_NODES: nodes, MAP_TOPICS: topics, MAP_LINKS: links, MAP_STATUS: status, MAP_TASKS: tasks } = ctx.window;
const byId = Object.fromEntries(nodes.map(n => [n.id, n]));
function current(id) {
  assert.ok(Object.hasOwn(byId, id), 'Unknown or obsolete MapID ' + id);
  assert.equal(canonical(id), id);
}

test('every former MapID resolves without adding duplicate nodes or losing filters', () => {
  assert.equal(Object.keys(byId).length, nodes.length);
  for (const n of nodes) {
    current(n.id);
    assert.equal(n.id.startsWith('given-'), n.k === 'as', n.id);
    for (const id of [...(n.related || []), ...Object.keys(n.via || {})]) current(id);
  }
  for (const [old, id] of Object.entries(former)) {
    current(id);
    assert.equal(searchId(old), id);
    for (const prefix of ['', 'research/', 'proofs/', 'theorems/'])
      assert.equal(resolve(prefix + old, byId, topics), prefix + id);
    if (byId[id].k === 'op') assert.equal(resolve('rq-' + old, byId, topics), id);
  }
  for (const id of ['map', 'proofs/critical', 'research/group-1', 'unsolved'])
    assert.equal(resolve(id, byId, topics), id);
});

test('Status, TODO, dependency links and article bookmarks use current IDs', () => {
  for (const t of tasks) current(t.parent);
  for (const id of Object.keys(status.firstChecked)) current(id);
  for (const [id, axioms] of Object.entries(status.leanAxioms)) {
    current(id);
    axioms.forEach(current);
    const ordered = Object.keys(status.axiomPaths[id] || {}).sort((a, b) => parseInt(a.slice(1), 10) - parseInt(b.slice(1), 10));
    assert.deepEqual(ordered, Array.from(axioms), id);
  }
  for (const id of Object.keys(status.axiomPaths)) current(id);
  for (const mod of status.modules) mod.boxes.forEach(current);
  for (const key of Object.keys(links)) {
    key.split('>').forEach(current);
    assert.equal(searchLink(key), key);
  }
  for (const file of ['info/index.html', 'info/spheres.html', 'tools/checked.html']) {
    for (const [, id] of read(file).matchAll(/href="\.\.\/#([\w-]+)"/g))
      if (!['map', 'research', 'proofs', 'theorems', 'unsolved', 'overview', 'list'].includes(id)) current(id);
  }
});

test('Status shows each listed assumption once without changing proof status', () => {
  const expected = new Set(tasks.filter(t => t.section === 'Assumptions' &&
    byId[t.parent].k === 'as').map(t => t.parent));
  assert.deepEqual(Array.from(status.assumptionIds), [...expected]);
  const model = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const all = model.ledger(), shown = model.ledger({ listedOnly: true });
  const ids = shown.columns.filter(d => d.type === 'as').map(d => d.id);
  const totals = status.assumptionIds.map(id => shown.rows.filter(r => r.marks.some(d => d.id === id)).length);
  assert.deepEqual([...totals], [...totals].sort((a, b) => b - a), 'TODO and Status put the most required inputs first');
  assert.equal(ids.length, expected.size);
  assert.deepEqual(new Set(ids), expected);
  const visible = new Set(shown.columns);
  assert.equal(shown.rows.length, all.rows.length);
  for (const [i, row] of shown.rows.entries()) {
    const full = all.rows[i];
    assert.equal(row.n, full.n);
    assert.equal(row.done, full.done, row.n.id);
    for (const field of ['marks', 'some'])
      assert.deepEqual(row[field], full[field].filter(d => visible.has(d)), row.n.id);
  }
  for (const d of shown.columns)
    assert.ok(shown.rows.some(r => r.marks.includes(d) || r.some.includes(d)), d.id);
  assert.ok(read('status/viz-ledger.js').includes('m.ledger({ listedOnly: true })'));
});

test('Status includes the exact MapID or link ID in hover text', () => {
  const env = vm.createContext({ window: { MAP_STATUS: status },
    document: { createElement: () => ({ getContext: () => null }) } });
  vm.runInContext(read('status/kit.js'), env);
  const { StatusKit: kit } = env.window;
  for (const node of nodes) assert.ok(kit.mapTitle(node.t, node.id).includes('<code>' + node.id + '</code>'));
  for (const key of Object.keys(links)) {
    assert.ok(kit.mapTitle('Link', ...key.split('>')).includes(key.replace('>', '&gt;')));
  }
});

test('the map shows every declaration type, named input and direct premise', () => {
  const { MAP_DECLS: declarations, MAP_INPUTS: inputs } = ctx.window;
  const layout = require('../layout');
  const graph = require('../model').build({ nodes, links, status, layout });
  const premises = nodes.filter(n => n.k === 'as');
  const visible = new Set(layout.compute(nodes).edges.filter(e => !e.shortcut).map(e => e.from + '>' + e.to));
  for (const n of nodes) for (const ref of n.lean || []) {
    const d = declarations[ref];
    assert.ok(d.text && d.line > 0, ref);
    if (!d.signature) {
      assert.match(status.proofAudit.snapshot, /^[a-f0-9]{40}$/);
      assert.ok(d.text.includes(ref.split('.').pop().split(':').pop()), ref);
    }
    for (const hyp of d.hyps) {
      const src = declarations[hyp] || inputs[hyp];
      assert.ok(src?.text && src.line > 0, hyp);
      if (n.k !== 'pr' || !['theorem', 'lemma'].includes(d.kind)) continue;
      for (const premise of premises.filter(p => p.lean.includes(hyp)))
        assert.ok(graph.info[n.id].ancestors.has(premise.id), premise.id + ' in ' + ref);
    }
  }
  for (const n of premises) {
    assert.ok(graph.down[n.id]?.length, n.id);
    for (const edge of graph.down[n.id]) {
      assert.ok(visible.has(edge.key), edge.key);
      assert.equal(edge.kind, 'premise', edge.key);
      const [caller, ...path] = edge.path;
      assert.ok(declarations[caller].hyps.includes(path.at(-1)), edge.key);
    }
  }
});

test('derived bit inputs keep their old bookmarks and distinguish theorem calls from supplied premises', () => {
  const model = require('../model').build({ nodes, links, status, layout: require('../layout') });
  for (const [id, labels] of [['finite-state-geometry', ['a1', 'a7', 'a8']], ['pure-state-reachability', ['a1', 'a11']]]) {
    assert.equal(canonical('given-' + id), id);
    assert.equal(byId[id].k, 'pr');
    assert.equal(model.info[id].strict, true);
    assert.deepEqual(new Set(status.leanAxioms[id].map(s => s.split('-')[0])), new Set(labels));
    assert.ok(!status.assumptionIds.includes('given-' + id));
  }
  for (const id of ['finite-state-geometry', 'reachable-pure-bits']) {
    const n = byId[id];
    assert.ok(model.down[id].some(e => links[e.key].suppliedBy));
    for (const e of model.down[id]) {
      const link = links[e.key];
      if (!link.suppliedBy) continue;
      assert.equal(link.kind, 'premise');
      assert.ok(n.lean.includes(link.suppliedBy));
      assert.equal(link.path.at(-1), n.provides);
      assert.ok(ctx.window.MAP_DECLS[link.path[0]].hyps.includes(n.provides));
    }
  }
  assert.equal(canonical('given-single-sector'), 'pure-state-reachability');
  assert.ok(model.info['reachable-pure-bits'].strict);
  assert.ok(model.info['reachable-pure-bits'].ancestors.has('a11-continuous-reversibility'));
  assert.ok(!model.info['reachable-pure-bits'].ancestors.has('control-lifting'));
  assert.ok(!model.info['pure-state-reachability'].ancestors.has('given-single-sector'));
});

test('finite locality, channels and copying have checked paths without assuming field locality', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const tables = new Set([1, 4, 5, 6, 9].map(i => graph.axioms[i - 1].id));
  const finite = new Set(graph.axioms.slice(0, 18).map(n => n.id));
  const field = 'spacelike-commutation';
  const basis = 'product-preparation-basis', channels = 'quantum-channel-representations';
  const ledger = graph.ledger().rows;
  for (const [id, inputs, parent, target] of [
    [basis, tables, 'product-state-preparation', 'Laboratory:independent'],
    ['finite-locality', tables, basis, byId[basis].mainProof],
    [channels, finite, 'finite-quantum-reconstruction', byId['finite-quantum-reconstruction'].mainProof],
    ['quantum-broadcasting', finite, channels, 'FiniteChannels:analyze']
  ]) {
    const link = links[parent + '>' + id];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], byId[id].mainProof);
    assert.equal(link.path.at(-1), target);
    assert.deepEqual(new Set(status.leanAxioms[id]), inputs);
    assert.ok(!graph.info[id].ancestors.has(field));
    assert.ok(graph.info[id].strict, id);
    assert.ok(ledger.find(r => r.n.id === id).done, id);
  }
});

test('five experimental laws use the approved sources in both Map and Status', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const ledger = graph.ledger({ listedOnly: true }).rows;
  const todo = read('todo.txt').split('\n');
  const a19 = 'a19-local-relativity', a22 = 'a22-energy-lower-bound';
  const a25 = 'a25-inverse-power-lower-bound', a26 = 'a26-no-arbitrarily-strong-shielding';
  const clock = 'stationary-time-law', screen = 'static-response', linksTest = 'collision-tests';
  const ray = 'null-generator', vector = 'two-derivative-electromagnetism';
  for (const [id, clauses] of [
    [clock, [[a19, 'HilbertClocks:FromAxioms.SourceNode.A19.hilbertClock']]],
    [screen, [[a26, 'ChannelReadings:FromAxioms.SourceNode.A26.isolation']]],
    [linksTest, [[a19, 'ChannelReadings:FromAxioms.SourceNode.A19.collision']]],
    [ray, [[a19, 'LocalGenerators:FromAxioms.SourceNode.A19.nullChart']]],
    [vector, [[a19, 'VectorReadings:FromAxioms.SourceNode.A19.flux'],
      [a22, 'VectorReadings:FromAxioms.SourceNode.A22.vectorTrials']]]
  ]) {
    const old = 'given-' + id;
    assert.equal(canonical(old), id);
    assert.equal(byId[id].k, 'pr');
    assert.ok(!status.assumptionIds.includes(old));
    assert.ok(!todo.includes(old));
    assert.deepEqual(new Set(status.leanAxioms[id]), new Set(clauses.map(([source]) => source)));
    assert.ok(graph.info[id].strict, id);
    assert.ok(ledger.find(row => row.n.id === id).done, id);
    for (const [source, target] of clauses) {
      const link = links[source + '>' + id];
      assert.equal(link.kind, 'premise');
      assert.equal(link.path[0], byId[id].mainProof);
      assert.equal(link.path.at(-1), target);
    }
  }
  assert.equal(canonical('given-vector-equation'), vector);
  assert.deepEqual(new Set(status.leanAxioms['nonzero-matter-coupling']), new Set([a25, a26]));
  for (const [from, to] of [[clock, 'stone-generator'], [screen, 'nonzero-matter-coupling'],
    [linksTest, 'universal-gravitational-coupling'], [ray, 'light-sheet-regularity']]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path.at(-1), byId[from].mainProof);
  }
  for (const [to, name] of [['physical-wave-polarizations', 'polarization'],
    ['maxwell-static-exchange', 'exchange'], ['external-leg-factorization', 'mixed'],
    ['tree-level-soft-poles', 'scalar'], ['dirac-soft-photon-emission', 'spinor'],
    ['curved-spacetime-maxwell', 'curved']]) {
    const link = links[vector + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], 'VectorApplications:' + name);
    assert.match(link.path.at(-1), /^VectorReadings:/);
  }
  assert.ok(graph.info['radiation-entropy-flux-bounds'].strict);
  assert.ok(ledger.find(row => row.n.id === 'radiation-entropy-flux-bounds').done);
});

test('the family scan and pickup tests supply the measured charges', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const { rows, columns } = graph.ledger({ listedOnly: true });
  const family = 'fermion-family', old = 'given-' + family, a19 = 'a19-local-relativity';
  const traces = 'anomaly-traces', sums = 'gauge-anomaly-cancellation';
  const charges = 'charge-quantization-from-anomalies', intensity = 'polarization-intensities';
  assert.equal(canonical(old), family);
  assert.equal(canonical('given-cast'), family);
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.ok(!status.assumptionIds.includes(old) && !columns.some(c => c.id === old));
  for (const id of [family, traces, intensity, sums, charges, 'neutral-yukawa-couplings']) {
    assert.equal(byId[id].k, 'pr');
    assert.deepEqual([...status.leanAxioms[id]], [a19]);
    assert.ok(graph.info[id].strict && rows.find(row => row.n.id === id).done, id);
  }
  const source = links[a19 + '>' + family];
  assert.equal(source.kind, 'premise');
  assert.equal(source.path[0], 'FamilyReadings:fermion_family');
  assert.equal(source.path.at(-1), 'FamilyReadings:FromAxioms.SourceNode.A19.familyTest');
  for (const [from, to] of [[family, traces], [family, sums], [family, charges], [intensity, sums], [sums, charges],
    [charges, 'neutral-yukawa-couplings']]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], byId[to].mainProof);
    assert.equal(link.path.at(-1), byId[from].mainProof);
  }
  for (const name of ['minimal_needed', 'family_test', 'excludes_neutrino'])
    assert.ok(byId[family].lean.includes('FamilyReadings:' + name));
  assert.ok(!columns.some(c => c.id === 'given-' + intensity));
  for (const id of [sums, charges, 'neutral-yukawa-couplings']) {
    const proof = ctx.window.MAP_DECLS[byId[id].mainProof];
    assert.ok(proof.hyps.includes('FamilyReadings:FromAxioms.SourceNode.A19.familyTest'));
    assert.ok(proof.hyps.includes('TorusReadings:FromAxioms.SourceNode.A19.polarization'));
    assert.ok(!proof.hyps.includes('PolarizationRates:unchanged'));
    assert.ok(!proof.hyps.includes('Charges:Consistent'));
  }
});

test('the scan supplies an actual charge for the Dirac and Maxwell calculations', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const { rows, columns } = graph.ledger({ listedOnly: true });
  const charged = 'charged-species', old = 'given-' + charged, family = 'fermion-family';
  const qed = 'quantum-electrodynamics', coulomb = 'one-photon-coulomb-law';
  const scan = 'FamilyReadings:FromAxioms.SourceNode.A19.familyTest';
  const pickups = 'TorusReadings:FromAxioms.SourceNode.A19.polarization';
  assert.equal(canonical(old), charged);
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.ok(!columns.some(c => c.id === old));
  for (const [id, name] of [[charged, 'charged_species'], [qed, 'maxwell_dirac'], [coulomb, 'coulomb']]) {
    const key = 'ChargeReadings:' + name;
    assert.equal(byId[id].mainProof, key);
    const proof = ctx.window.MAP_DECLS[key];
    assert.ok(proof.hyps.includes(scan), id);
    assert.ok(!proof.hyps.includes(pickups), id);
    assert.ok(!proof.hyps.includes('PhysicalInputs:Charged'), id);
    assert.deepEqual([...status.leanAxioms[id]], ['a19-local-relativity'], id);
    assert.ok(graph.info[id].strict && rows.find(r => r.n.id === id).done, id);
  }
  for (const [from, to, target] of [[family, charged, byId[family].mainProof],
    [charged, qed, byId[charged].mainProof], [qed, coulomb, 'ChargeReadings:like_charge_exchange']]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], byId[to].mainProof);
    assert.equal(link.path.at(-1), target);
  }
  const lepton = links['charge-quantization-from-anomalies>' + qed];
  assert.equal(lepton.path[0], 'ChargeReadings:electron_exchange');
  assert.equal(lepton.path.at(-1), 'TorusReadings:measured_charges');
  assert.ok(ctx.window.MAP_DECLS[lepton.path[0]].hyps.includes(pickups));
  assert.ok(byId[charged].lean.includes('ChargeReadings:sharp'));
  assert.ok(byId[charged].lean.includes('ChargeReadings:scan_alone'));
  const conditional = ctx.window.MAP_DECLS['ChargeReadings:positive_exchange'];
  const measured = ctx.window.MAP_DECLS['ChargeReadings:like_charge_exchange'];
  assert.ok(conditional.hyps.includes('PhysicalInputs:Charged'));
  assert.ok(measured.hyps.includes(scan));
  assert.ok(!measured.hyps.includes('PhysicalInputs:Charged'));
  assert.ok(!measured.hyps.includes(pickups));
  assert.deepEqual([...links[qed + '>' + coulomb].path], ['ChargeReadings:coulomb',
    'ChargeReadings:maxwell_energy', 'ChargeReadings:like_charge_exchange']);
});

test('the A19 pickups give both shifts while general regulated tests retain their premises', () => {
  const id = 'polarization-intensities', old = 'given-' + id;
  const general = 'regulated-anomaly-tests', flux = 'chiral-flux-balance';
  assert.equal(canonical(old), id);
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.equal(byId[id].mainProof, 'TorusReadings:polarization_intensities');
  const source = links['a19-local-relativity>' + id];
  assert.equal(source.kind, 'premise');
  assert.equal(source.path[0], byId[id].mainProof);
  assert.equal(source.path.at(-1), 'TorusReadings:FromAxioms.SourceNode.A19.polarization');
  for (const name of ['trials_iff', 'calibrated_test', 'examples', 'reference_needed'])
    assert.ok(byId[id].lean.includes('TorusReadings:' + name));
  for (const name of ['polarization_intensities', 'fixed_geometry', 'calibrated', 'of_samples',
    'scan_insufficient', 'saturation_counterexample'])
    assert.ok(byId[id].lean.includes('PolarizationReadings:' + name), name);
  for (const name of ['both_of_closed_flux', 'both_of_detectors'])
    assert.ok(byId[general].lean.includes('PolarizationReadings:' + name), name);
  for (const name of ['measure', 'compatible_sizes', 'flux_balance', 'detector_sources'])
    assert.ok(byId[general].lean.includes('TorusReadings:' + name));
  for (const input of ['chiral-measure-invariance', flux, 'frame-detector-sources'])
    assert.ok(!status.assumptionIds.includes(input));
  const alternative = links[flux + '>' + general];
  assert.equal(alternative.kind, 'proof');
  assert.equal(alternative.path[0], 'ArrayReadings:flux_family');
  assert.equal(alternative.path.at(-1), 'ArrayReadings:chiral_flux_balance');
  const proof = ctx.window.MAP_DECLS['PolarizationReadings:cancellation_of_flux'];
  assert.ok(proof.hyps.includes('FluxPump:admits'));
  assert.ok(proof.hyps.includes('PolarizationReadings:Calibrated'));
  assert.ok(proof.hyps.includes('FamilyReadings:FromAxioms.SourceNode.A19.familyTest'));
  assert.ok(!proof.hyps.includes('PolarizationRates:unchanged'));
});

test('the transverse current test selects the free light mode before applying Maxwell', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const rows = graph.ledger({ listedOnly: true }).rows;
  const a19 = 'a19-local-relativity', a22 = 'a22-energy-lower-bound';
  const vector = 'two-derivative-electromagnetism', wave = 'free-light-mode', flat = 'flat-spacetime-maxwell';
  const old = 'given-' + wave;
  assert.equal(canonical(old), wave);
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.equal(byId[wave].mainProof, 'LightReadings:free_light_mode');
  assert.equal(byId[flat].mainProof, 'LightReadings:flat');
  assert.equal(byId[vector].mainProof, 'VectorReadings:two_derivative_electromagnetism');
  for (const id of [wave, flat]) {
    assert.equal(byId[id].k, 'pr');
    assert.deepEqual(new Set(status.leanAxioms[id]), new Set([a19, a22]), id);
    assert.ok(graph.info[id].strict && rows.find(row => row.n.id === id).done, id);
  }
  const source = links[a19 + '>' + wave];
  assert.equal(source.kind, 'premise');
  assert.equal(source.path[0], byId[wave].mainProof);
  assert.equal(source.path.at(-1), 'LightReadings:FromAxioms.SourceNode.A19.currentTest');
  for (const [from, to] of [[vector, wave], [wave, flat], [vector, flat]]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], byId[to].mainProof);
    assert.equal(link.path.at(-1), byId[from].mainProof);
  }
  for (const name of ['transfer', 'test_iff', 'screened', 'unscreened', 'examples'])
    assert.ok(byId[wave].lean.includes('LightReadings:' + name));
  for (const name of ['vacuum_iff', 'null_wave', 'driven_error'])
    assert.ok(byId[flat].lean.includes('LightReadings:' + name));
  assert.ok(!rows.some(row => row.marks.some(d => d.id === old || d.id === wave)));
});

test('record transfers supply the signal cone, relay test and frame order', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const ledger = graph.ledger({ listedOnly: true }).rows;
  const access = 'signal-access', relay = 'signal-relay', frames = 'inertial-frame-action';
  const a19 = 'a19-local-relativity', a20 = 'a20-forward-causality', a21 = 'a21-finite-propagation-speed';
  for (const id of [access, frames]) {
    const old = 'given-' + id;
    assert.equal(canonical(old), id);
    assert.ok(!status.assumptionIds.includes(old));
    assert.ok(!read('todo.txt').split('\n').includes(old));
  }
  for (const id of [access, relay, frames]) {
    assert.equal(byId[id].k, 'pr');
    assert.deepEqual(new Set(status.leanAxioms[id]), new Set([a19, a20, a21]));
    assert.ok(graph.info[id].strict, id);
    assert.ok(ledger.find(row => row.n.id === id).done, id);
  }
  for (const [from, to, source] of [
    [a19, access, 'RecordSignals:FromAxioms.SourceNode.A19.records'],
    [a21, access, 'RecordSignals:FromAxioms.SourceNode.A21.trials'],
    [a19, relay, 'PhysicalSources:FromAxioms.SourceNode.A19'],
    [access, relay, byId[access].mainProof],
    [relay, frames, byId[relay].mainProof]
  ]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, byId[from].k === 'ax' ? 'premise' : 'proof');
    assert.equal(link.path[0], byId[to].mainProof);
    assert.equal(link.path.at(-1), source);
  }
});

test('shared rods and rest clocks calibrate the measured frames and particle results', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const rows = graph.ledger({ listedOnly: true }).rows;
  const a19 = 'a19-local-relativity', rod = 'rod-calibration', shell = 'mass-shell';
  const sources = new Set([a19, 'a20-forward-causality', 'a21-finite-propagation-speed']);
  for (const [id, proof] of [
    ['rod-calibration', 'FrameReadings:rod_calibration'],
    ['affine-lorentz-transformations', 'FrameReadings:affine_frames'],
    ['frame-counterexamples', 'FrameReadings:excluded_dilation'],
    ['inertial-frame-transformations', 'FrameReadings:aligned_boost'],
    ['invariant-speed', 'FrameReadings:invariant_speed'],
    ['mass-shell', 'MassReadings:mass_shell'],
    ['lorentz-double-cover', 'ParticleReadings:double_cover'],
    ['massive-particle-representation', 'ParticleReadings:massive_waves'],
    ['spin-quantization', 'ParticleReadings:spin_labels'],
    ['half-integer-helicity', 'ParticleReadings:helicity_labels'],
    ['particle-hilbert-spaces', 'ParticleReadings:hilbert'],
    ['momentum-frame-equivalence', 'ParticleReadings:momentum_frames'],
    ['projective-poincare-lift', 'ParticleReadings:projective'],
    ['particle-irreducibility', 'ChartSymmetries:irreducible'],
    ['particle-representation-equivalence', 'ChartSymmetries:labels'],
    ['continuous-spin', 'ChartSymmetries:continuous_spin'],
    ['continuous-spin-labels', 'ChartSymmetries:continuous_labels'],
    ['positive-energy-families', 'ChartSymmetries:positive_energy']
  ]) {
    assert.equal(byId[id].mainProof, proof, id);
    assert.deepEqual(new Set(status.leanAxioms[id]), sources, id);
    assert.ok(graph.info[id].strict && rows.find(row => row.n.id === id).done, id);
  }
  assert.equal(links[a19 + '>' + rod].path.at(-1), 'FrameReadings:FromAxioms.SourceNode.A19.rod');
  assert.equal(links[a19 + '>' + shell].path.at(-1), 'MassReadings:FromAxioms.SourceNode.A19.massClock');
  for (const [from, to] of [
    ['inertial-frame-action', rod],
    [rod, 'affine-lorentz-transformations'],
    ['affine-lorentz-transformations', 'inertial-frame-transformations'],
    ['inertial-frame-transformations', 'invariant-speed'],
    ['invariant-speed', shell],
    [rod, 'lorentz-double-cover'],
    ['lorentz-double-cover', 'massive-particle-representation'],
    ['massive-particle-representation', 'spin-quantization'],
    ['particle-hilbert-spaces', 'momentum-frame-equivalence']
  ]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof', to);
    assert.equal(link.path[0], byId[to].mainProof, to);
    assert.equal(link.path.at(-1), byId[from].mainProof, from);
  }
});

test('spacelike field commutation uses the field clause and the speed bound', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const id = 'spacelike-commutation', old = 'given-' + id;
  const forward = 'a20-forward-causality', speed = 'a21-finite-propagation-speed';
  assert.equal(canonical(old), id);
  assert.equal(byId[id].k, 'pr');
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.deepEqual(new Set(status.leanAxioms[id]), new Set([forward, speed]));
  assert.ok(graph.info[id].strict);
  assert.ok(graph.ledger().rows.find(r => r.n.id === id).done);
  const clause = links[forward + '>' + id];
  assert.equal(clause.path.at(-1), 'FieldLocality:FromAxioms.SourceNode.A20.field');
  const cone = links['forward-influence-cone>' + id];
  assert.equal(cone.kind, 'proof');
  assert.equal(cone.path.at(-1), 'PhysicalConsequences:forward_cone');
  for (const [child, source] of [['free-spin-statistics', 'PulseCausality:free_statistics'],
    ['general-spin-statistics', 'PairReadings:clock']]) {
    const link = links[id + '>' + child];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], child === 'free-spin-statistics' ?
      'ModeReadings:exchange' : 'PairReadings:exchange_from_readings');
    assert.ok(link.path.includes(source), child);
    if (child === 'general-spin-statistics') {
      assert.ok(links['paired-field-access>' + child].path.includes('PairReadings:paired_field_access'));
    }
    assert.equal(link.path.at(-1), byId[id].mainProof);
    assert.ok(graph.info[child].strict, child);
  }
});

test('measured test closure follows reconstruction and only the separate chart needs calibration', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const all = new Set(graph.axioms.slice(0, 18).map(n => n.id));
  const closure = 'test-limit-closure', measured = 'exact-bit-tests', external = 'exact-laboratory-tests';
  const expected = [
    ['weighted-laboratories', 'OrderedLaboratories:weighted_laboratories'],
    [closure, 'FiniteTests:FromAxioms.FiniteData.test_limit_closure'],
    [measured, 'FiniteTests:FromAxioms.FiniteData.exact_bit_tests']
  ];
  for (const [id, proof] of expected) {
    assert.equal(canonical('given-' + id), id);
    assert.equal(byId[id].k, 'pr');
    assert.equal(byId[id].mainProof, proof);
    assert.ok(!status.assumptionIds.includes('given-' + id));
    assert.ok(graph.info[id].strict, id);
    assert.ok(graph.ledger().rows.find(row => row.n.id === id).done, id);
  }
  assert.deepEqual(new Set(status.leanAxioms['weighted-laboratories'].map(a => a.split('-')[0])),
    new Set(['a1', 'a4', 'a5', 'a6']));
  for (const id of [closure, measured]) {
    assert.deepEqual(new Set(status.leanAxioms[id]), all);
    assert.ok(!graph.info[id].ancestors.has('weight-calibration'));
  }
  assert.equal(links['finite-quantum-reconstruction>' + closure].path.at(-1),
    byId['finite-quantum-reconstruction'].mainProof);
  for (const id of [measured, external]) {
    const link = links[closure + '>' + id];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path.at(-1), byId[closure].mainProof);
  }
  assert.ok(graph.info[external].strict);
  assert.equal(links['weight-calibration>' + external].kind, 'proof');
  const finite = graph.info['finite-quantum-reconstruction'];
  assert.ok(finite.strict);
  for (const id of ['register-calibration', 'pair-control-extension', 'pair-paths', 'proper-level-faces',
    'local-pair-actions', 'single-level-face', 'pair-face-calibration']) {
    assert.equal(canonical('given-' + id), id);
    assert.ok(finite.ancestors.has(id), id);
    assert.ok(!status.assumptionIds.includes('given-' + id), id);
  }
  for (const id of ['control-lifting', 'weight-calibration', 'test-limit-closure', 'exact-bit-tests'])
    assert.ok(!finite.ancestors.has(id), id);
  assert.ok(graph.info['exact-laboratory-tests'].ancestors.has('weight-calibration'));
  assert.ok(graph.info['paths-to-device-names'].ancestors.has('control-lifting'));
  assert.equal(links['register-calibration>finite-quantum-reconstruction'].path.at(-1), 'FiniteRecords:ports');
});

test('isolated scattering is measured in A19 before extracting the pole', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const chain = ['scattering-process', 'external-leg-factorization', 'soft-emission-factor'];
  const ledger = graph.ledger({ listedOnly: true }).rows;
  for (const id of [...chain, 'tree-level-soft-poles']) {
    assert.deepEqual(Array.from(status.leanAxioms[id]), ['a19-local-relativity'], id);
    assert.ok(graph.info[id].strict && ledger.find(r => r.n.id === id).done, id);
  }
  for (const [from, to] of [[chain[0], chain[1]], [chain[1], chain[2]], [chain[1], 'tree-level-soft-poles']]) {
    const edge = links[from + '>' + to];
    assert.equal(edge.kind, 'proof');
    assert.equal(edge.path[0], byId[to].mainProof);
    assert.equal(edge.path.at(-1), byId[from].mainProof);
  }
  assert.ok(byId[chain[0]].lean.includes('ScatteringExample:example_frames'));
});

test('closed-cell momentum and the same deflections give universal coupling', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const rows = graph.ledger({ listedOnly: true }).rows;
  const a19 = 'a19-local-relativity', cells = 'connected-collisions';
  const universal = 'universal-gravitational-coupling';
  assert.equal(canonical('given-' + cells), cells);
  assert.ok(!status.assumptionIds.includes('given-' + cells));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + cells));
  assert.deepEqual(Array.from(status.leanAxioms[cells]), [a19]);
  assert.deepEqual(Array.from(links[a19 + '>' + cells].path),
    ['CollisionCell:connected_collisions', 'CollisionCell:FromAxioms.SourceNode.A19.closedCell']);
  assert.deepEqual(new Set(status.leanAxioms[universal]),
    new Set([a19, 'a25-inverse-power-lower-bound', 'a26-no-arbitrarily-strong-shielding']));
  for (const id of [cells, universal]) {
    assert.ok(graph.info[id].strict && rows.find(r => r.n.id === id).done, id);
  }
  for (const from of [cells, 'collision-tests', 'nonzero-matter-coupling']) {
    const link = links[from + '>' + universal];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], byId[universal].mainProof);
    assert.equal(link.path.at(-1), byId[from].mainProof);
  }
  assert.ok(byId[cells].lean.includes('CollisionCell:three_species'));
  assert.ok(byId[cells].lean.includes('CollisionCell:separated_pairs'));
});

test('A19 gives wave coverage before A22 supplies the common packet energy floor', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const rows = graph.ledger({ listedOnly: true }).rows;
  const a19 = 'a19-local-relativity', response = 'regular-metric-response';
  const order = 'two-derivative-gravity', spin = 'spin-two-reciprocity';
  assert.equal(canonical('given-' + response), response);
  assert.ok(!status.assumptionIds.includes('given-' + response));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + response));
  assert.deepEqual(Array.from(links[a19 + '>' + response].path),
    ['MetricReadings:regular_metric_response', 'MetricReadings:FromAxioms.SourceNode.A19.metric']);
  const wave = 'wave-spectrum', equation = 'linearized-einstein-equation', a22 = 'a22-energy-lower-bound';
  assert.equal(canonical('given-wave-spectrum'), wave);
  assert.ok(!status.assumptionIds.includes('given-wave-spectrum'));
  assert.ok(!read('todo.txt').split('\n').includes('given-wave-spectrum'));
  assert.equal(byId[wave].mainProof, 'WaveReadings:wave_spectrum');
  assert.equal(byId[spin].mainProof, 'WaveReadings:reciprocity');
  assert.equal(byId[equation].mainProof, 'WaveReadings:linearized_einstein');
  const tensor = 'einstein-tensor-linearization';
  assert.equal(byId[tensor].mainProof, 'WaveReadings:tensor_limit');
  for (const id of [response, order, wave]) {
    assert.deepEqual(Array.from(status.leanAxioms[id]), [a19], id);
    assert.ok(graph.info[id].strict && rows.find(r => r.n.id === id).done, id);
  }
  for (const [from, to] of [
    [response, order], [response, wave], [wave, spin], [spin, equation], [order, equation], [equation, tensor]
  ]) {
    const link = links[from + '>' + to];
    assert.equal(link.kind, 'proof');
    assert.equal(link.path[0], byId[to].mainProof);
    assert.equal(link.path.at(-1), byId[from].mainProof);
    // The geometric limit is independent of the separate matter coupling result.
    assert.deepEqual(Array.from(link.breaks || []), to === tensor ? ['universal-gravitational-coupling'] : []);
  }
  assert.deepEqual(Array.from(links['einstein-tensor-conservation>' + tensor].path), [
    'WaveReadings:tensor_limit', 'Curvature:weak_field_conservation_from_bianchi',
    'Curvature:einstein_tensor_conserved'
  ]);
  assert.equal(links[a22 + '>' + spin].path.at(-1), 'WaveReadings:FromAxioms.SourceNode.A22.packetClock');
  for (const id of [spin, equation, tensor]) {
    assert.deepEqual(new Set(status.leanAxioms[id]), new Set([a19, a22]), id);
    assert.ok(graph.info[id].strict && rows.find(r => r.n.id === id).done, id);
  }
  assert.ok(byId[spin].lean.includes('WaveReadings:nonlinear_excluded'));
  assert.ok(byId[spin].lean.includes('WaveReadings:realized_iff'));
  assert.ok(byId[response].lean.includes('MetricReadings:excludes_contact'));
  assert.ok(byId[response].lean.includes('MetricReadings:Example.finite_imbalance'));
});

test('every quantum result has a checked foundation in both Map and Status', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const rows = graph.ledger({ listedOnly: true }).rows;
  const quantum = graph.results.filter(n => graph.info[n.id].part === 'one');
  assert.ok(quantum.length >= 81);
  for (const { id } of quantum) {
    assert.ok(status.leanAxioms[id].length && graph.info[id].strict, id);
    const row = rows.find(r => r.n.id === id);
    assert.ok(row.done && !row.marks.length && !row.some.length, id);
  }
  for (const [id, axiom] of [['control-lifting','a10-closed-reversible-controls'],
    ['weight-calibration','a6-joint-readout'], ['scattering-process','a19-local-relativity']]) {
    assert.deepEqual(Array.from(status.leanAxioms[id]), [axiom], id);
    assert.equal(canonical('given-' + id), id);
    assert.ok(!status.assumptionIds.includes('given-' + id));
    assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  }
  for (const id of ['qubit-model-witness', 'quantum-model-axioms', 'quantum-error-correction',
    'quantum-erasure-capacity', 'schumacher-compression', 'lindblad-dynamics',
    'dyson-expansion', 'adiabatic-evolution']) {
    const path = links['finite-quantum-reconstruction>' + id].path;
    assert.equal(path[0], byId[id].mainProof, id);
    assert.equal(path.at(-1), byId['finite-quantum-reconstruction'].mainProof, id);
  }
});

test('completed joint readout bookmarks lead to the cut theorem and its counterexample', () => {
  const id = 'jointly-accessible-records';
  for (const hash of [id, 'joint-records', 'rq-joint-records', 'rq-' + id])
    assert.equal(resolve(hash, byId, topics), id);
  assert.ok(byId[id].lean.some(k => k.endsWith('.jointly_accessible_records')));
  assert.ok(byId[id].lean.some(k => k.endsWith('.ball_counterexample')));
  assert.ok(!tasks.some(t => t.proofId === id));
});

test('predicting the cosmological constant has its own open question and Lean target', () => {
  const id = 'cosmological-constant-prediction';
  assert.equal(byId[id].k, 'op');
  const task = tasks.find(t => t.id === id);
  assert.equal(task.section, 'Unsolved');
  assert.equal(task.target, 'cosmologicalConstantPrediction');
  assert.equal(status.firstChecked[id], undefined);
});

test('vacuum energy bookmarks lead to the open problem, with a separate checked null dust model', () => {
  const id = 'vacuum-energy-gravity', model = 'null-dust-vacuum-shift';
  for (const name of [id, 'vacuum-energy', 'cosmological-constant'])
    for (const prefix of ['', 'rq-']) assert.equal(resolve(prefix + name, byId, topics), id);
  assert.equal(byId[id].k, 'op');
  const task = tasks.find(t => t.parent === id);
  assert.equal(task.section, 'Unsolved');
  assert.equal(task.target, 'cosmologicalConstant');
  assert.ok(byId[id].related.includes(model));
  assert.equal(status.firstChecked[id], undefined);
  assert.ok(status.firstChecked[model]);
  assert.equal(byId[model].k, 'pr');
  assert.equal(byId[model].mainProof, 'VacuumEnergy:model');
  assert.equal(links['einstein-tensor-conservation>' + model].path[0], 'VacuumSource:covariance');
  for (const key of ['VacuumSource:shift_iff', 'VacuumPulse:total_mass',
    'VacuumExpansion:expansion_limit', 'VacuumEnergy:exterior'])
    assert.ok(byId[model].lean.includes(key));
});

test('the latest Status snapshot counts the same proofs, dependencies and inputs as the map', () => {
  const current = status.history.at(-1);
  assert.equal(current.files, status.modules.length);
  assert.equal(current.theorems, ctx.window.MAP_THEOREMS.length);
  assert.equal(current.checked, nodes.filter(n => n.k === 'pr').length);
  assert.equal(current.todoAssumptions, nodes.filter(n => n.k === 'as').length);
  assert.equal(current.arrows, Object.keys(links).length);
  assert.equal(current.proofArrows, Object.values(links).filter(e => e.kind === 'proof').length);
  assert.equal(current.missingArrows, 0);
});

test('the two rate orderings supply the detector reading at the attainable speed', () => {
  const id = 'horizon-thermometry', old = 'given-' + id;
  assert.equal(canonical(old), id);
  assert.equal(canonical('given-horizon-fields'), id);
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.deepEqual([...status.leanAxioms[id]], ['a20-forward-causality', 'a21-finite-propagation-speed']);
  const path = links[id + '>horizon-temperature'].path;
  assert.equal(path[0], 'HorizonReadings:horizon_temperature');
  assert.equal(path.at(-1), 'HorizonReadings:thermometry');
  assert.equal(links['signal-access>' + id].path.at(-1), 'RecordSignals:maximum');
  for (const thm of path)
    assert.ok(!ctx.window.MAP_DECLS[thm].hyps.includes('PhysicalInputs:ThermalReading'));
  for (const n of ['rates', 'calibration', 'unequal_contacts', 'narrow', 'packet_limit', 'continuum'])
    assert.ok(byId[id].lean.includes('HorizonReadings:' + n));
  assert.ok(!status.assumptionIds.includes('given-stationary-horizon-correlator'));
  assert.equal(byId['hawking-temperature'].mainProof, 'BlackHoleReadings:hawking');
  const proof = links['stationary-horizon-correlator>hawking-temperature'];
  assert.equal(proof.kind, 'proof');
  assert.ok(proof.path.includes('BlackHoleReadings:hartle_hawking'));
});

test('AdS fixes the sign and constructs the vacuum from two smooth profiles', () => {
  const id = 'ads-einstein-equation', old = 'given-' + id;
  assert.equal(canonical(old), id);
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.equal(links['anti-de-sitter-metric>' + id].path.at(-1), 'AntiDeSitter:smooth_ads_einstein');
  const target = 'ads3-boundary-reconstruction';
  assert.equal(links['signal-access>' + target].path.at(-1), 'RecordSignals:signal_access');
  const path = links[id + '>' + target].path;
  assert.equal(path[0], 'AdSReadings:boundary');
  assert.equal(path.at(-1), 'AdSReadings:ads_einstein_equation');
  assert.ok(path.includes('AdSReadings:bondi_vacuum'));
  assert.ok(!ctx.window.MAP_DECLS[path[0]].hyps.includes('AdSGravity:Vacuum'));
  assert.ok(byId[id].lean.includes('AdSReadings:negative_iff'));
  assert.ok(byId[target].lean.includes('AdSReadings:unique_metric'));
});

test('fixed-generator repeatability supplies the observer and particle bounds', () => {
  const id = 'observer-energy-positivity', old = 'given-' + id;
  assert.equal(canonical(old), id);
  assert.ok(!status.assumptionIds.includes(old));
  assert.ok(!read('todo.txt').split('\n').includes(old));
  assert.deepEqual([...status.leanAxioms[id]], ['a22-energy-lower-bound']);
  const clause = 'ObserverReadings:FromAxioms.SourceNode.A22.repeatable';
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  assert.equal(links['a22-energy-lower-bound>' + id].path.at(-1), clause);
  for (const [target, proof] of [['positive-energy-spectrum', 'spectrum'],
    ['positive-energy-classification', 'classification']]) {
    const path = links[id + '>' + target].path;
    assert.equal(path[0], 'ObserverReadings:' + proof);
    assert.equal(path.at(-1), 'ObserverReadings:particle_floor');
    const hyps = ctx.window.MAP_DECLS[path[0]].hyps;
    assert.ok(hyps.includes(clause));
    assert.ok(!hyps.includes('PremiseLinks:EnergyFloor'));
  }
  assert.equal(links[id + '>general-spin-statistics'].path[0], 'ObserverReadings:support');
  assert.ok(byId[id].lean.includes('ObserverReadings:single_insufficient'));
  assert.ok(byId[id].lean.includes('WindowEnergy:negative'));
});

test('smooth diagonal tests give word support and the shell meter gives the mass law', () => {
  const path = links['observer-energy-positivity>wightman-reconstruction'].path;
  assert.equal(path[0], 'WordReadings:measured');
  assert.ok(path.includes('WordReadings:support_of_trials'));
  assert.equal(path.at(-1), 'ObserverReadings:nonnegative');
  const check = ctx.window.MAP_DECLS['WordReadings:word_support'];
  assert.ok(check.hyps.includes('WordReadings:distributional'));
  assert.ok(!check.hyps.includes('ConnectedSpectrum:WordSupport'));
  assert.match(check.signature, /distributional w → FromAxioms.ConnectedSpectrum.WordSupport w$/);
  for (const name of ['detect', 'inversion', 'iff_words', 'connected'])
    assert.equal(ctx.window.MAP_DECLS['WordReadings:' + name].kind, 'theorem');
  assert.ok(!status.assumptionIds.includes('given-free-field-modes'));
  assert.ok(!read('todo.txt').includes('The distributional spectrum condition on scalar Wightman functions'));
  assert.ok(!read('todo.txt').includes('positive Källén–Lehmann measure'));
  for (const [node, proof, clause] of [
    ['wightman-reconstruction', 'LehmannReadings:kallen_lehmann', 'shellMeter'],
    ['quantized-maxwell-field', 'MaxwellReadings:maxwell', 'photonPulses'],
    ['vacuum-cyclicity', 'InteriorReadings:reeh_schlieder', 'interiorSources']
  ]) {
    assert.equal(byId[node].mainProof, proof);
    const readings = links['a19-local-relativity>' + node].path;
    assert.equal(readings[0], proof);
    assert.ok(readings.at(-1).endsWith('.A19.' + clause));
  }
  assert.ok(byId['wightman-reconstruction'].lean.includes('LehmannReadings:recover_masses'));
  for (const name of ['reduce', 'far_pairing', 'rigidity'])
    assert.ok(byId['vacuum-cyclicity'].lean.includes('SliceReadings:' + name));
});

test('free exchange builds the tagged realization from separate pulse readings', () => {
  const id = 'free-spin-statistics';
  const clause = 'TaggedReadings:FromAxioms.SourceNode.A19.taggedPulses';
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  assert.equal(links['a19-local-relativity>' + id].path.at(-1), clause);
  const path = links['spacelike-commutation>' + id].path;
  assert.equal(path[0], 'ModeReadings:exchange');
  assert.ok(path.includes('TaggedReadings:exchange'));
  assert.equal(path.at(-1), 'FieldLocality:spacelike_commutation');
  const proof = ctx.window.MAP_DECLS[path[0]];
  assert.ok(proof.hyps.includes(clause));
  assert.ok(!proof.hyps.includes('PulseCausality:Realizes'));
  assert.ok(!proof.hyps.includes('PremiseLinks:Microcausal'));
  assert.ok(!proof.hyps.includes('PremiseLinks:GivenField'));
  assert.ok(ctx.window.MAP_DECLS['TaggedReadings:exchange'].hyps.includes('PremiseLinks:GivenField'));
  assert.equal(links['free-field-modes>' + id].path[0], path[0]);
  assert.ok(!read('todo.txt').includes('Realize each spacelike free-field vacuum contraction'));
});

test('the boundary experiment provides the cylinder weights and the BTZ trace identity', () => {
  const id = 'modular-spectrum', clause = 'BoundaryReadings:FromAxioms.SourceNode.A19.boundaryTest';
  for (const former of ['given-' + id, 'given-cardy-state-count', 'given-cardy'])
    assert.equal(canonical(former), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  assert.equal(links['a19-local-relativity>' + id].path.at(-1), clause);
  const path = links[id + '>cardy-btz-entropy'].path;
  assert.equal(path[0], 'BoundaryReadings:horizon');
  assert.equal(path.at(-1), 'BoundaryReadings:thermal');
  const proof = ctx.window.MAP_DECLS[path[0]];
  assert.ok(proof.hyps.includes(clause));
  for (const name of ['exponential', 'rotate_cell', 'finite_sum', 'cycle', 'modular', 'thermal'])
    assert.equal(ctx.window.MAP_DECLS['BoundaryReadings:' + name].kind, 'theorem');
});

test('finite relative entropy supplies the cut and slope used on both light sheet routes', () => {
  const id = 'entropy-flux-bounds', clause = 'EntropyReadings:FromAxioms.SourceNode.A19.fluxTest';
  assert.equal(canonical('given-' + id), id);
  assert.equal(canonical('given-entropy-flow'), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  assert.equal(links['a19-local-relativity>' + id].path.at(-1), clause);
  const path = links[id + '>light-sheet-entropy-bound'].path;
  assert.equal(path[0], 'EntropyReadings:integrated');
  assert.equal(path.at(-1), 'EntropyReadings:entropy_flux_bounds');
  assert.ok(path.includes('EntropyReadings:stationary'));
  assert.equal(links[id + '>light-sheet-record-crossing'].path[0], 'EntropyReadings:projection');
  assert.ok(!ctx.window.MAP_DECLS[path[0]].hyps.includes('EinsteinSheet:StationaryFlux'));
  for (const name of ['relative', 'bound', 'rate', 'smooth', 'conditions'])
    assert.equal(ctx.window.MAP_DECLS['EntropyReadings:' + name].kind, 'theorem');
});

test('the capture heat proof separates optical errors from the entropy trial', () => {
  const id = 'capture-heat-bound', clause = 'CaptureReadings:FromAxioms.SourceNode.A19.captureTest';
  assert.equal(canonical('given-' + id), id);
  assert.equal(canonical('given-heat'), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.equal(links['a19-local-relativity>' + id].path.at(-1), clause);
  assert.equal(links['entropy-flux-bounds>' + id].path.at(-1), 'EntropyReadings:rate');
  assert.equal(links[id + '>capture-record-bound'].path.at(-1), 'CaptureReadings:heat');
  assert.ok(!ctx.window.MAP_DECLS['CaptureReadings:first_law'].hyps.includes(clause));
  assert.ok(ctx.window.MAP_DECLS['CaptureReadings:heat'].hyps.includes(clause));
  for (const name of ['identity', 'error_bound', 'first_law'])
    assert.equal(ctx.window.MAP_DECLS['CaptureReadings:' + name].kind, 'theorem');
});

test('the closed shell and capture entropy readings give the largest readable count', () => {
  const id = 'fixed-area-capture', target = 'capture-record-bound';
  assert.equal(canonical('given-' + id), id);
  assert.equal(canonical('given-capture'), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  const shell = 'ShellReadings:FromAxioms.SourceNode.A19.closedCapture';
  assert.equal(links['a19-local-relativity>' + id].path.at(-1), shell);
  const path = links[id + '>' + target].path;
  assert.equal(path[0], 'ShellReadings:capacity');
  assert.equal(path.at(-1), 'ShellReadings:fixed_area_capture');
  const inputs = ctx.window.MAP_DECLS[path[0]].hyps;
  assert.ok(inputs.includes(shell));
  assert.ok(inputs.includes('CaptureReadings:FromAxioms.SourceNode.A19.captureTest'));
  assert.ok(!inputs.includes('AreaCapacity:Capturable'));
  assert.ok(!inputs.includes('AreaCapacity:HeatLaw'));
  assert.equal(links['capture-heat-bound>' + target].path[0], path[0]);
});

test('the regular circle and boundary log count supply the rotating first law and crossing', () => {
  const id = 'btz-thermal-reference', main = 'BTZReadings:btz_thermal_reference';
  for (const old of ['given-' + id, 'given-btz']) assert.equal(canonical(old), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  for (const [parent, end] of [['rotating-btz-black-hole', 'BTZ:lapse_factors'],
                              ['cardy-btz-entropy', 'BTZCount:asymptotic']]) {
    const path = links[parent + '>' + id].path;
    assert.equal(path[0], main);
    assert.equal(path.at(-1), end);
  }
  const page = links[id + '>hawking-page-transition'].path;
  assert.equal(page[0], 'BTZReadings:page');
  assert.equal(page.at(-1), 'BTZReadings:scaled');
  for (const root of [main, page[0]])
    assert.ok(ctx.window.MAP_DECLS[root].hyps.includes('BoundaryReadings:FromAxioms.SourceNode.A19.boundaryTest'));
});

test('the work and trial experiments supply stability to the measured heavy response', () => {
  const id = 'stable-quadratic-energy', root = 'WorkReadings:stable_quadratic_energy';
  const clause = 'WorkReadings:FromAxioms.SourceNode.A19.work';
  assert.equal(canonical('given-' + id), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  const path = links['a19-local-relativity>' + id].path;
  assert.equal(path[0], root);
  assert.equal(path.at(-1), clause);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(clause));
  const trials = 'WorkReadings:FromAxioms.SourceNode.A22.finiteTrials';
  assert.equal(links['a22-energy-lower-bound>' + id].path.at(-1), trials);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(trials));
  const heavy = links[id + '>heavy-mass-expansion'].path;
  assert.equal(heavy[0], 'WorkReadings:heavy_mass_expansion');
  assert.equal(heavy.at(-1), root);
});

test('the measured joint entropy gives localized record weights in the causal past', () => {
  const id = 'localized-record', root = 'StorageReadings:localized_record';
  const clause = 'StorageReadings:FromAxioms.SourceNode.A19.storage';
  assert.equal(canonical('given-' + id), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  const path = links['a19-local-relativity>' + id].path;
  assert.equal(path[0], root);
  assert.equal(path.at(-1), clause);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(clause));
  const crossing = links[id + '>light-sheet-record-crossing'].path;
  assert.equal(crossing.at(-1), root);
  assert.ok(crossing.includes('StorageReadings:crosses'));
});

test('a sealed finite array provides the closed current to the storage theorem', () => {
  const id = 'closed-entropy-current', root = 'SealedReadings:closed_entropy_current';
  const clause = 'SealedReadings:FromAxioms.SourceNode.A19.sealedArray';
  assert.equal(canonical('given-' + id), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  const path = links['a19-local-relativity>' + id].path;
  assert.equal(path[0], root);
  assert.equal(path.at(-1), clause);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(clause));
  const crossing = links[id + '>light-sheet-record-crossing'].path;
  assert.equal(crossing[0], 'SealedReadings:crosses');
  assert.equal(crossing.at(-1), root);
  assert.ok(ctx.window.MAP_DECLS[crossing[0]].hyps.includes('StorageReadings:FromAxioms.SourceNode.A19.storage'));
});

test('the sealed scans and measured stress supply the rest-frame width estimate', () => {
  const id = 'opposing-light-sheets', root = 'SlabReadings:opposing_light_sheets';
  const clause = 'SlabReadings:FromAxioms.SourceNode.A19.scans';
  assert.equal(canonical('given-' + id), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  const path = links['a19-local-relativity>' + id].path;
  assert.equal(path[0], root);
  assert.equal(path.at(-1), clause);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(clause));
  assert.equal(canonical('given-slab'), id);
  const rest = 'isolated-rest-frame-slab';
  assert.equal(canonical('given-' + rest), rest);
  assert.ok(!status.assumptionIds.includes('given-' + rest));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + rest));
  assert.equal(links['closed-entropy-current>' + id].path.at(-1), 'SealedReadings:closed_entropy_current');
  assert.equal(links['a19-local-relativity>' + rest].path.at(-1), 'SlabReadings:FromAxioms.SourceNode.A19.slabStress');
  for (const [parent, end] of [[id, root], [rest, 'SlabReadings:isolated_rest_frame_slab']]) {
    const path = links[parent + '>bekenstein-bound'].path;
    assert.equal(path[0], 'SlabReadings:shear_free_width');
    assert.equal(path.at(-1), end);
  }
  for (const name of ['boost', 'budgets', 'least', 'minimizing', 'width_bound'])
    assert.equal(ctx.window.MAP_DECLS['SlabReadings:' + name].kind, 'theorem');
});

test('heat and radiation proofs retain the finite tests and calibrated readouts', () => {
  const decls = ctx.window.MAP_DECLS;
  for (const [id, name] of [
    ['jacobson-heat-law', 'RindlerReadings:jacobson_heat_law'],
    ['radiation-profile', 'RadiationReadings:radiation_profile'],
    ['radiation-cut', 'RadiationReadings:radiation_cut'],
  ]) {
    assert.ok(!status.assumptionIds.includes(id));
    assert.ok(byId[id].lean.includes(name));
    assert.equal(decls[name].kind, 'theorem');
  }
  assert.ok(decls['RindlerReadings:einstein'].hyps.includes('RindlerReadings:pencils'));
  for (const name of ['scan', 'window'])
    assert.ok(decls['RadiationReadings:flux'].hyps.includes('RadiationReadings:' + name));
});

test('a common gain bounds arbitrary finite selections at the unscaled point', () => {
  const id = 'convergent-local-expansion', root = 'ExpansionReadings:convergent_local_expansion';
  const clause = 'ExpansionReadings:FromAxioms.SourceNode.A19.fixedGain';
  assert.equal(canonical('given-' + id), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  const path = links['a19-local-relativity>' + id].path;
  assert.equal(path[0], root);
  assert.equal(path.at(-1), clause);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(clause));
  const estimate = links[id + '>leading-gravity-matter-action'].path;
  assert.equal(estimate.at(-1), root);
  assert.ok(estimate.includes('ExpansionReadings:leading'));
  for (const name of ['range_bound', 'absolute_real', 'absolute_complex', 'rescaled'])
    assert.equal(ctx.window.MAP_DECLS['ExpansionReadings:' + name].kind, 'theorem');
});

test('resolved components and finite selections supply both inputs to the leading bound', () => {
  const id = 'action-symmetries', root = 'ActionReadings:action_symmetries';
  const clause = 'ActionReadings:FromAxioms.SourceNode.A19.actionTest';
  assert.equal(canonical('given-' + id), id);
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  const path = links['a19-local-relativity>' + id].path;
  assert.equal(path[0], root);
  assert.equal(path.at(-1), clause);
  assert.ok(ctx.window.MAP_DECLS[root].hyps.includes(clause));
  const target = 'leading-gravity-matter-action';
  const estimate = links[id + '>' + target].path;
  assert.equal(estimate[0], 'ActionReadings:leading');
  assert.equal(estimate.at(-1), root);
  assert.equal(links['convergent-local-expansion>' + target].path[0], estimate[0]);
  for (const name of ['gaugeTest', 'sourceTest'])
    assert.ok(read('axioms.txt').includes('FromAxioms.SourceNode.A19.' + name));
});

test('flat fluxes for rational charges leave the general colour test separate', () => {
  const decls = ctx.window.MAP_DECLS;
  for (const [id, name] of [
    ['chiral-measure-invariance', 'ChiralArrays:colour_obstruction'],
    ['chiral-flux-balance', 'ChiralArrays:both'],
    ['frame-detector-sources', 'FrameDetector:gauss']
  ]) {
    assert.ok(!status.assumptionIds.includes(id));
    assert.ok(byId[id].lean.includes(name));
    assert.equal(decls[name].kind, 'theorem');
  }
  assert.ok(decls['ChiralArrays:both'].hyps.includes('PolarizationRates:unchanged'));
  assert.ok(decls['ChiralArrays:chiral_flux_balance'].hyps.includes('TorusReadings:FromAxioms.SourceNode.A19.polarization'));
  assert.ok(byId['chiral-flux-balance'].lean.includes('ChiralArrays:irrational_test'));
  assert.ok(byId['chiral-measure-invariance'].lean.includes('ChiralArrays:colour_test'));
  assert.ok(byId['frame-detector-sources'].lean.includes('ChiralArrays:detector_obstruction'));
  assert.ok(decls['ChiralArrays:detector_sources'].hyps.includes('TorusReadings:FromAxioms.SourceNode.A19.polarization'));
  assert.ok(!decls['ChiralArrays:both'].hyps.includes('FluxPump:admits'));
});

function checkMeasurements([id, root, inputs, uses]) {
  assert.equal(canonical('given-' + id), id);
  assert.equal(byId[id].k, 'pr');
  assert.ok(!status.assumptionIds.includes('given-' + id));
  assert.ok(!read('todo.txt').split('\n').includes('given-' + id));
  assert.equal(byId[id].mainProof, root);
  for (const [source, ref] of Object.entries(inputs)) {
    const [clause, call] = Array.isArray(ref) ? ref : [ref, root];
    const path = links[source + '>' + id].path;
    assert.equal(path[0], call);
    assert.equal(path.at(-1), clause);
    if (clause.includes('FromAxioms.SourceNode.A19.'))
      assert.ok(read('axioms.txt').includes(clause.split(':')[1]));
  }
  for (const [target, call] of Object.entries(uses)) {
    const path = links[id + '>' + target].path;
    assert.equal(path[0], call);
    assert.equal(path.at(-1), root);
  }
}

test('ScaleReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['collider-response-scale', 'ScaleReadings:collider_response_scale', {'a19-local-relativity': 'ScaleReadings:FromAxioms.SourceNode.A19.heavyTest'}, {'collider-gravity-bound': 'ScaleReadings:collider_bound'}]);
});

test('BathReadings, HeatReadings, FlightReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['radiation-background', 'BathReadings:radiation_background', {'a19-local-relativity': 'BathReadings:FromAxioms.SourceNode.A19.bath'}, {'pair-freeze-out': 'BathReadings:freeze_bound'}]);
  checkMeasurements(['jacobson-heat-law', 'HeatReadings:jacobson_heat_law', {'a19-local-relativity': 'HeatReadings:FromAxioms.SourceNode.A19.localHorizon'}, {'jacobson-einstein-equation': 'HeatReadings:einstein'}]);
  checkMeasurements(['radiation-profile', 'HeatReadings:radiation_profile', {'a19-local-relativity': 'HeatReadings:FromAxioms.SourceNode.A19.radiationScan'}, {'radiation-entropy-flux-bounds': 'HeatReadings:entropy_bounds'}]);
  checkMeasurements(['radiation-cut', 'HeatReadings:radiation_cut', {'a19-local-relativity': 'HeatReadings:FromAxioms.SourceNode.A19.radiationWindow'}, {'radiation-entropy-flux-bounds': 'HeatReadings:entropy_bounds'}]);
  checkMeasurements(['boltzmann-equation', 'FlightReadings:boltzmann_equation', {'a19-local-relativity': 'FlightReadings:FromAxioms.SourceNode.A19.flights'}, {'boltzmann-entropy-production': 'FlightReadings:entropy_production'}]);
});

test('WeakReadings, ReplicaReadings, ArrayReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['electroweak-parameters', 'WeakReadings:electroweak_parameters', {'a19-local-relativity': 'WeakReadings:FromAxioms.SourceNode.A19.doublet'}, {'electroweak-masses-and-mixing': 'WeakReadings:gauge_masses'}]);
  checkMeasurements(['neutral-decay-model', 'WeakReadings:neutral_decay_model', {'a19-local-relativity': 'WeakReadings:FromAxioms.SourceNode.A19.neutralPairs'}, {'weak-doublet-charges': 'WeakReadings:total_width'}]);
  checkMeasurements(['ryu-takayanagi', 'ReplicaReadings:ryu_takayanagi', {'a19-local-relativity': 'ReplicaReadings:FromAxioms.SourceNode.A19.replica'}, {'ads-interval-entropy': 'ReplicaReadings:interval'}]);
  checkMeasurements(['chiral-measure-invariance', 'ArrayReadings:chiral_measure_invariance', {'a19-local-relativity': 'ArrayReadings:FromAxioms.SourceNode.A19.chiralTest'}, {'regulated-anomaly-tests': 'ArrayReadings:sums'}]);
  checkMeasurements(['chiral-flux-balance', 'ArrayReadings:chiral_flux_balance', {'a19-local-relativity': 'ArrayReadings:FromAxioms.SourceNode.A19.phaseReturn'}, {'regulated-anomaly-tests': 'ArrayReadings:flux_family'}]);
  checkMeasurements(['frame-detector-sources', 'ArrayReadings:frame_detector_sources', {'a19-local-relativity': 'ArrayReadings:FromAxioms.SourceNode.A19.phaseReturn'}, {'regulated-anomaly-tests': 'ArrayReadings:detector_family'}]);
});

test('GasReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['gas-sheet-controls', 'GasReadings:gas_sheet_controls', {'a19-local-relativity': 'GasReadings:FromAxioms.SourceNode.A19.gasBeam'}, {'gas-light-sheet-bound': 'GasReadings:bound'}]);
});

test('SurfaceReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['stationary-horizon-geometry', 'SurfaceReadings:stationary_horizon_geometry', {'a19-local-relativity': 'SurfaceReadings:FromAxioms.SourceNode.A19.surface'}, {'black-hole-area-entropy': 'SurfaceReadings:area_law'}]);
});

test('MaxwellReadings, MassBins, LehmannReadings, InteriorReadings, SliceReadings, ModeReadings, HistoryReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['free-field-modes', 'ModeReadings:free_field_modes', {'a19-local-relativity': 'TaggedReadings:FromAxioms.SourceNode.A19.taggedPulses'}, {'free-spin-statistics': 'ModeReadings:exchange'}]);
  checkMeasurements(['convergent-laboratory-data', 'HistoryReadings:convergent_laboratory_data', {'a19-local-relativity': 'HistoryReadings:FromAxioms.SourceNode.A19.refinement', 'finite-quantum-reconstruction': 'TestExtension:reconstruct'}, {'laboratory-vacuum-reconstruction': 'HistoryReadings:vacuum'}]);
  checkMeasurements(['history-translation-spectra', 'HistoryReadings:history_translation_spectra', {'a19-local-relativity': 'HistoryReadings:FromAxioms.SourceNode.A19.shiftComparison', 'observer-energy-positivity': 'ObserverReadings:nonnegative'}, {'laboratory-vacuum-reconstruction': 'HistoryReadings:vacuum'}]);
});

test('GaussianReadings, WedgeReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['scalar-wedge-vacuum', 'WedgeReadings:scalar_wedge_vacuum', {'a19-local-relativity': 'WedgeReadings:FromAxioms.SourceNode.A19.scalarPackets', 'observer-energy-positivity': 'ObserverReadings:nonnegative'}, {'kms-boundary-condition': 'WedgeReadings:temperature'}]);
});

test('the combined Lean check covers all 22 experimental derivations and their map proofs', () => {
  const audit = read('lean/CheckAssumptionReadings.lean');
  const rows = [...audit.matchAll(/\("([\w-]+)", #\[([\s\S]*?)\]\)/g)];
  const imports = new Set([...audit.matchAll(/^import FromAxioms\.(\w+)$/gm)].map(m => m[1]));
  const catalogue = new Set(ctx.window.MAP_THEOREMS.map(row => row[0]));
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const readings = [...audit.matchAll(/FromAxioms\.SourceNode\.A19\.(\w+)/g)].map(m => m[1]);
  const declared = [...imports].flatMap(file => [...read('lean/FromAxioms/' + file + '.lean')
    .matchAll(/^(?:def|structure|abbrev) SourceNode\.A19\.(\w+)/gm)].map(m => m[1]));
  const book = new Set(read('axioms.txt').split('\n'));
  assert.equal(readings.length, 35);
  assert.deepEqual(readings.slice().sort(), declared.sort());
  for (const name of readings) assert.ok(book.has('FromAxioms.SourceNode.A19.' + name), name);
  assert.equal(rows.length, 22);
  assert.equal(new Set(rows.map(row => row[1])).size, rows.length);
  for (const [, id, names] of rows) {
    const results = [...names.matchAll(/FromAxioms\.(\w+)\.(\w+)/g)].map(([, file, name]) => {
      assert.ok(imports.has(file), file);
      const result = file + ':' + name;
      assert.ok(catalogue.has(result), result);
      return result;
    });
    assert.ok(results.includes(byId[id].mainProof), id);
    assert.ok(graph.info[id].strict, id);
    assert.equal(canonical('given-' + id), id);
    const path = links['a19-local-relativity>' + id].path;
    assert.equal(path[0], byId[id].mainProof);
    assert.match(path.at(-1), /:FromAxioms\.SourceNode\.A19\./);
  }
});

test('Status keeps all results and their actual Lean paths when there are no input columns', () => {
  const model = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const noColumns = { ...model, ledger: () => ({ rows: model.ledger().rows, columns: [] }) };
  let chart;
  const kit = {
    css: () => 'system-ui', mapLink: id => '../#' + id,
    plural: (n, one, many) => n + ' ' + (n === 1 ? one : many),
    el: (tag, attrs, children = []) => ({ tag, attrs, children, append: e => children.push(e) })
  };
  vm.runInNewContext(read('status/viz-ledger.js'), {
    window: { StatusKit: kit }, StatusPage: { add: s => { chart = s; } }
  });
  const parent = kit.el('div', {});
  const table = chart.render(parent, { model: noColumns, status });
  assert.equal(table.rows.length, model.ledger().rows.length);
  assert.equal(new Set(table.rows.map(r => r.id)).size, table.rows.length);
  assert.equal(table.rows.filter(r => r.proof === 'From axioms').length, model.counts.numbered);
  assert.equal(table.rows.filter(r => r.proof === 'Standard Lean only').length, model.counts.standard);
  assert.match(parent.children[0].children[0].children[0], /Mathematical foundations/);
  assert.doesNotMatch(chart.lede({ model: noColumns }), /0 distinct assumptions/);
  for (const r of table.rows) {
    const m = model.info[r.id];
    assert.deepEqual(Array.from(r.inputs, a => a.href), Array.from(m.leanAxioms, kit.mapLink));
    if (m.grayInputs?.length) assert.equal(r.proof, 'Gray result upstream', r.id);
    else if (m.proofStatus === 'standard') assert.equal(r.proof, 'Standard Lean only', r.id);
    else if (!m.hasFoundation && byId[r.id].k === 'pr') assert.equal(r.proof, 'No indexed axiom path', r.id);
  }
});

test('ComponentReadings, PairReadings, HorizonModes, SchwarzschildPackets, ScalarPatches, ScalarScaling, KillingReadings, PacketContinuity, KruskalReadings, BlackHoleReadings use the measured inputs and feed the checked consequences', () => {
  checkMeasurements(['interacting-field-model', 'ComponentReadings:interacting_field_model', {'a19-local-relativity': 'ComponentReadings:FromAxioms.SourceNode.A19.componentScan', 'observer-energy-positivity': 'ObserverReadings:nonnegative'}, {'general-spin-statistics': 'PairReadings:exchange_from_readings'}]);
  checkMeasurements(['spacelike-field-tests', 'ComponentReadings:spacelike_field_tests', {'a19-local-relativity': 'ComponentReadings:FromAxioms.SourceNode.A19.spacelikeScan'}, {'general-spin-statistics': 'PairReadings:exchange_from_readings'}]);
  checkMeasurements(['paired-field-access', 'PairReadings:paired_field_access', {'a19-local-relativity': 'PairReadings:FromAxioms.SourceNode.A19.pairedPulses', 'a20-forward-causality': 'FieldLocality:FromAxioms.SourceNode.A20.field', 'a21-finite-propagation-speed': 'PhysicalSources:FromAxioms.SourceNode.A21', 'finite-quantum-reconstruction': 'TestExtension:reconstruct', 'observer-energy-positivity': 'ObserverReadings:nonnegative'}, {'general-spin-statistics': 'PairReadings:exchange_from_readings'}]);
  checkMeasurements(['stationary-horizon-correlator', 'BlackHoleReadings:hartle_hawking', {'a19-local-relativity': 'BlackHoleReadings:FromAxioms.SourceNode.A19.kruskalProbes', 'schwarzschild-radius': 'KruskalMetric:isometry'}, {'hawking-temperature': 'BlackHoleReadings:hawking'}]);
});


test('measured applications trace from their designated Lean proof to a numbered premise', () => {
  const graph = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const applications = {
    'helicity-reflection': 'MirrorReadout:reflection',
    'pauli-exclusion': 'ModeApplications:pauli',
    'polarization-shift': 'CollisionReadout:moments',
    'charge-conservation': 'CollisionReadout:charge',
    'higher-spin-soft-decoupling': 'CollisionReadout:decoupling',
    'scalar-emission-vertex': 'WaveApplications:scalar',
    'light-and-gravity-wave-speed': 'WaveApplications:null_wave',
    'thermal-boson-occupation': 'ThermalReadout:occupation',
    'colour-singlet-charges': 'ChargeApplications:nucleons',
    'null-geodesic-deviation': 'PencilReadout:focusing',
    'local-phase-invariance': 'ChargeApplications:phase',
    'null-screen-ricci-trace': 'PencilReadout:trace',
    'light-sheet-record-bound': 'TestedCapacity:sheet',
    'conditional-area-bound': 'TestedCapacity:capacity',
    'boundary-stress-to-metric': 'BoundaryTransport:metric',
    'brown-henneaux-central-charge': 'BoundaryTransport:unique_charge',
    'charged-scalar-field': 'ModeApplications:scalar',
    'register-area-bound': 'TestedCapacity:area',
  };
  for (const [id, ref] of Object.entries(applications)) {
    const box = byId[id], info = graph.info[id];
    assert.equal(box.mainProof, ref, id);
    assert.ok(box.lean.includes(ref), id);
    assert.ok(info.strict && info.leanAxioms.length, id);
    for (const source of info.leanAxioms) {
      const trace = info.axiomPaths[source];
      assert.equal(trace[0], ref, id);
      assert.ok(byId[source].lean.includes(trace.at(-1)), id);
    }
  }
});
