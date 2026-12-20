const test = require('node:test'), assert = require('node:assert/strict');
const { proofGraph } = require('./theorem-audit');
const { loadMap } = require('./registry');
const { build } = require('../model');

function fixture() {
  const decls = {};
  function proof(code, id, uses = []) {
    const ref = 'math/T:' + id;
    decls[ref] = { kind: 'theorem', logicalAxioms: [], uses, stmt: [] };
    return { id, code, k: 'pr', mainProof: ref, lean: [ref] };
  }
  const a = proof('M1', 'a');
  const b = proof('M2', 'b', ['helper']);
  const c = proof('M3', 'c', [a.mainProof, b.mainProof]);
  const nodes = [c, b, a];
  decls.helper = { kind: 'def', uses: [a.mainProof], stmt: [] };
  return { nodes, a, b, c, decls, graph: () => proofGraph(nodes, decls) };
}

test('proof paths include helpers and remove only genuinely transitive dependencies', () => {
  const { graph, a, b, c } = fixture();
  assert.deepEqual(graph(), {
    'b>c': { kind: 'proof', path: [c.mainProof, b.mainProof] },
    'a>b': { kind: 'proof', path: [b.mainProof, 'helper', a.mainProof] }
  });
});

test('a declaration in a type or a shared helper does not establish a theorem call', () => {
  const { graph, decls, a, b, c } = fixture();
  decls.helper = { uses: [], stmt: [a.mainProof] };
  decls[c.mainProof].uses = ['helper', b.mainProof];
  assert.deepEqual(graph(), { 'b>c': { kind: 'proof', path: [c.mainProof, b.mainProof] } });
});

test('a second proof, duplicate owner or dependency cycle fails the build', () => {
  const { graph, a, b, c, nodes, decls } = fixture();
  b.lean.push(c.mainProof);
  assert.throws(graph, /one public proof/);
  b.lean.pop();
  nodes.push({ ...a, id: 'alias', code: 'M4' });
  assert.throws(graph, /Repeated proof/);
  nodes.pop();
  decls[a.mainProof].uses.push(c.mainProof);
  assert.throws(graph, /cycle/);
});

test('each published edge joins the precise source and target and survives simplification', () => {
  const { MAP_NODES: nodes, MAP_LINKS: links, MAP_STATUS: status } = loadMap('formal', 'status-data');
  const m = build({ nodes, links, status, layout: require('../layout') });
  assert.equal(m.edges.length, Object.keys(links).length);
  const seen = new Set();
  for (const e of m.edges) {
    assert.ok(!e.dotted && !seen.has(e.key), e.key);
    seen.add(e.key);
    const src = m.byId[e.from], dst = m.byId[e.to];
    assert.equal(dst.k, 'pr');
    assert.ok(src.r < dst.r, e.key);
    assert.ok(!(m.up[dst.id] || []).some(other => m.info[other.from].ancestors.has(src.id)),
      'Redundant dependency ' + e.key);
    if (src.k === 'logic') {
      assert.equal(e.kind, 'logical');
      assert.deepEqual([...links[e.key].axioms], [src.declaration]);
    } else {
      assert.equal(e.kind, { ax: 'premise', constant: 'numerical', pr: 'proof' }[src.k]);
      assert.equal(e.path[0], dst.mainProof);
      assert.equal(e.path.at(-1), src.lean[0]);
      assert.equal(new Set(e.path).size, e.path.length, e.key);
    }
    if (e.kind === 'proof') {
      const rank = x => +x.code.slice(1);
      if (src.code[0] === dst.code[0]) assert.ok(rank(src) < rank(dst), e.key);
      assert.ok(!src.code.startsWith('P') || dst.code.startsWith('P'), e.key);
    }
  }
});

test('each holography proof stays separate from the open AdS/CFT target', () => {
  const { MAP_NODES: nodes, MAP_LINKS: links } = loadMap('formal');
  const open = nodes.find(n => n.id === 'exact-ads-cft');
  assert.equal(open.k, 'op');
  assert.equal(open.target, 'duality');
  assert.ok(!open.d.length && !open.lean);
  assert.ok(!Object.keys(links).some(key => key.split('>').includes(open.id)));
  for (const id of ['holographic-entropy', 'boundary-privacy', 'oscillator-unitary', 'bmn-two-loop',
    'btz-state-count', 'vacuum-dictionary', 'euclidean-reconstruction', 'finite-holography']) {
    const n = nodes.find(r => r.id === id);
    assert.match(n.code, /^M\d+$/);
    assert.match(n.mainProof, /^math\//);
  }
  assert.ok(open.related.includes('vacuum-dictionary'));
});
