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
  assert.deepEqual(new Set(m.info['conditional-area-bound'].someRoutes.map(d => d.id)),
    new Set([...sheets, ...capture].filter(id => !ids('conditional-area-bound').has(id))));
  assert.ok(sheets.has('given-light-sheet-record-crossing') && !capture.has('given-light-sheet-record-crossing'));
  assert.ok(['given-fixed-area-capture', 'given-capture-heat-bound'].every(id => capture.has(id) && !sheets.has(id)));
  assert.ok(m.unproven.every(e => m.byId[e.from].k !== 'op' && m.byId[e.to].k !== 'op'));
  assert.ok(rows.every(r => r.n.k !== 'op'));
  assert.equal(keys.size, columns.length);
  const byId = new Map(rows.map(r => [r.n.id, r]));
  assert.equal(byId.size, rows.length);
  for (const e of m.edges) {
    const key = 'arrow:' + e.key, ev = links[e.key];
    const checked = ['proof', 'premise'].includes(ev?.kind) && ev.path?.length >= 2;
    assert.equal(keys.has(key), !checked, e.key);
    if (checked) continue;
    const row = byId.get(e.to);
    assert.ok(row, e.to);
    assert.equal([...row.marks, ...row.some].filter(d => d.key === key).length, 1, key);
  }
  for (const n of nodes.filter(n => n.k === 'as')) assert.ok(keys.has('box:' + n.id), n.id);
  for (const d of columns) assert.ok(rows.some(r => r.marks.includes(d) || r.some.includes(d)), d.key);
  assert.equal(rows.filter(r => r.n.k === 'pr').length, m.counts.results);
  assert.equal(rows.filter(r => r.done).length, m.counts.strict);
});

function fixture(kinds, links) {
  const nodes = Object.entries(kinds).map(([id, k]) => ({ id, k, t: id, alternatives: id === 'either' }));
  const edges = Object.keys(links).map(k => {
    const [from, to] = k.split('>');
    return { from, to };
  });
  return build({ nodes, links, layout: { compute: () => ({ edges }) } });
}

test('an optional link stays optional downstream and does not double-count the citation', () => {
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
    assert.equal(row.done, true);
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
