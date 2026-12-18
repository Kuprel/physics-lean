const test = require('node:test'), assert = require('node:assert/strict');
const { build, STANDARD } = require('../model');
const { loadMap } = require('./registry');
const layout = require('../layout');

function graph() {
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: status } = loadMap('formal', 'status-data');
  return { nodes, links, status, layout };
}

test('the ledger covers every selected proof and its exact upstream sources', () => {
  const opts = graph(), m = build(opts);
  const ledger = m.ledger({ listedOnly: true });
  assert.ok(!ledger.columns.length && !m.unproven.length && !m.debts.length);
  assert.equal(ledger.rows.length, m.results.length);
  assert.equal(m.counts.standard + m.counts.numbered, m.results.length);
  for (const { n, marks, some, done } of ledger.rows) {
    const i = m.info[n.id], r = opts.status.proofAudit.results[n.id];
    assert.ok(done && !marks.length && !some.length && !i.grayInputs.length, n.id);
    assert.equal(i.proofStatus, n.code[0] === 'M' ? 'standard' : 'strict', n.id);
    assert.equal(i.hasFoundation, n.code[0] === 'P');
    const logical = STANDARD.flatMap((_, j) => r.logical & (1 << j) ? ['L' + (j + 1)] : []);
    assert.deepEqual(i.logicalAxioms.map(id => m.byId[id].code), logical, n.id);
    const roots = [...i.ancestors].filter(id => m.byId[id].k !== 'pr').map(id => m.byId[id].code);
    assert.deepEqual(new Set(roots), new Set([...logical, ...r.inputs]), n.id);
    if (n.code[0] === 'M') for (const id of i.ancestors)
      assert.ok(['logic', 'standard'].includes(m.info[id].proofStatus), id);
    for (const tag of r.inputs) {
      const id = tag.toLowerCase(), path = i.axiomPaths[id];
      assert.equal(path[0], n.mainProof);
      assert.equal(path.at(-1), m.byId[id].lean[0]);
    }
  }
});

test('losing evidence at one proof propagates through every downstream branch', () => {
  const opts = graph(), good = build(opts);
  const root = good.results.find(n => n.mathReview && good.info[n.id].descendants.size > 5);
  delete opts.status.proofAudit.results[root.id];
  const bad = build(opts);
  for (const n of good.results) {
    const affected = n === root || good.info[n.id].ancestors.has(root.id);
    assert.equal(bad.info[n.id].proofStatus === 'pr', affected, n.id);
    if (affected) assert.equal(bad.info[n.id].strict, false);
  }
});

test('Status decodes only the logical axioms recorded for the exact theorem', () => {
  const opts = graph();
  const n = opts.nodes.find(n => n.code === 'M1');
  const record = opts.status.proofAudit.results[n.id];
  for (const [logical, expected] of [[5, ['l1', 'l3']], [2, ['l2']], [0, []], [8, []], [undefined, []]]) {
    record.logical = logical;
    assert.deepEqual(build(opts).info[n.id].logicalAxioms, expected);
  }
  record.logical = 7;
  record.proof = 'math/Other:alternate';
  assert.deepEqual(build(opts).info[n.id].logicalAxioms, []);
});

test('a stale declaration or extra logical axiom never receives a verified color', () => {
  const opts = graph();
  const n = opts.nodes.find(n => n.code === 'M1');
  opts.status.proofAudit.results[n.id].proof = 'math/Other:alternate';
  assert.equal(build(opts).info[n.id].proofStatus, 'pr');
  opts.status.proofAudit.results[n.id].proof = n.mainProof;
  opts.status.proofAudit.standard.push('custom');
  const m = build(opts);
  assert.equal(m.counts.other, m.results.length);
});

for (const type of ['logical', 'proof', 'premise', 'numerical']) {
  test('a broken ' + type + ' link has a ledger column and cannot certify its target', () => {
    const opts = graph();
    const [key, link] = Object.entries(opts.links).find(([, e]) => e.kind === type);
    const [, to] = key.split('>');
    if (type === 'logical') link.axioms = ['extra'];
    else link.path[0] = 'wrong:caller';
    const m = build(opts);
    assert.equal(m.info[to].proofStatus, 'pr');
    const { columns, rows } = m.ledger();
    assert.equal(columns.length, 1);
    assert.equal(columns[0].edge.key, key);
    const row = rows.find(r => r.n.id === to);
    assert.ok(!row.done && row.marks.includes(columns[0]));
  });
}

test('a missing upstream physical input prevents classification even with a complete logical audit', () => {
  const opts = graph();
  const n = opts.nodes.find(n => n.code[0] === 'P' && opts.status.leanAxioms[n.id].length > 2);
  const lost = opts.status.leanAxioms[n.id].pop();
  assert.equal(build(opts).info[n.id].proofStatus, 'pr');
  opts.status.leanAxioms[n.id].push(lost);
  delete opts.status.axiomPaths[n.id][lost];
  assert.equal(build(opts).info[n.id].proofStatus, 'pr');
});

test('mathematical equations, physical applications and constant evaluations stay distinct', () => {
  const m = build(graph());
  for (const id of ['schrodinger-wave-equation', 'quantized-maxwell-field', 'spacelike-commutation',
    'einstein-equation-from-action', 'holevo-bound', 'quantum-pinsker', 'holographic-entropy', 'vacuum-dictionary']) {
    assert.equal(m.info[id].proofStatus, 'standard', id);
    assert.equal(m.info[id].leanAxioms.length + m.info[id].constants.length, 0, id);
  }
  for (const id of ['finite-quantum-reconstruction', 'schrodinger-evolution', 'detector-covariance']) {
    assert.equal(m.info[id].proofStatus, 'strict', id);
    assert.ok(m.info[id].leanAxioms.length > 0, id);
  }
  assert.deepEqual([...m.info['detector-covariance'].leanAxioms], ['a22']);
  assert.ok(m.info['schrodinger-evolution'].leanAxioms.includes('a25'));
  assert.ok(m.info['repeatability-positivity'].leanAxioms.includes('a27'));
  const scale = m.info['planck-energy'];
  assert.equal(scale.proofStatus, 'strict');
  assert.deepEqual([...scale.leanAxioms], []);
  assert.deepEqual([...scale.constants], ['c1', 'c2', 'c3', 'c4']);
});
