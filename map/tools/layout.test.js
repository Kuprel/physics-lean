const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const layout = require('../layout');
const ctx = vm.createContext({ window: {} });
for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research'])
  vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
const nodes = ctx.window.MAP_NODES;
const L = layout.compute(nodes);

test('one Lean root above the proofs, 13 physical inputs on each side, open questions below', () => {
  const boxes = Object.values(L.byId), root = L.byId['lean-axioms'];
  assert.deepEqual(boxes.filter(b => b.k === 'logic').map(b => b.id), ['lean-axioms']);
  const sources = nodes.filter(n => n.k === 'logic' || n.k === 'ax');
  assert.equal(sources.length, 27);
  assert.ok(sources.every(n => !n.d?.length));
  assert.equal(root.cx, L.W / 2);
  assert.ok(boxes.every(b => b === root || b.y > root.y + root.h));
  const proofs = boxes.filter(b => b.k === 'pr');
  const [left, right] = L.sides;
  for (const [side, col] of L.sides.entries()) {
    assert.equal(col.length, 13);
    col.forEach((b, i) => {
      assert.equal(b.id.split('-')[0], 'a' + (1 + i + side * 13));
      assert.equal(b.x, col[0].x);
      assert.equal(b.y, left[i].y);
      if (i) assert.ok(col[i - 1].y + col[i - 1].h < b.y);
    });
  }
  assert.ok(proofs.every(b => b.x > left[0].x + left[0].w && b.x + b.w < right[0].x));
  const open = nodes.filter(n => n.k === 'op');
  const x0 = Math.min(...open.map(n => L.byId[n.id].x));
  for (const n of open) {
    const b = L.byId[n.id];
    assert.equal(b.y, L.rowTop(n.r), n.id);
    assert.ok(Math.abs(b.x - x0 - n.c * L.G.COLW) <= 1, n.id);
    assert.ok(proofs.every(p => p.y + p.h < b.y), n.id);
  }
});

test('the mathematical results form the center and the open questions line up by subject', () => {
  const math = nodes.filter(n => n.mathReview);
  assert.ok(math.length > 0);
  for (const n of math) {
    const b = L.byId[n.id];
    assert.ok(Math.abs(b.cx - L.W / 2) < L.W / 4, n.id);
    assert.ok(n.d.length && n.d.every(id => id === 'lean-axioms' || L.byId[id].math), n.id);
  }
  for (const row of Object.values(L.rows)) {
    const first = row.findIndex(b => b.math), last = row.findLastIndex(b => b.math);
    if (first >= 0) assert.ok(row.slice(first, last + 1).every(b => b.math));
    if (row[0].k === 'op') {
      assert.ok(row.every(b => b.k === 'op' && b.y === row[0].y));
      assert.equal(new Set(row.map(b => b.x)).size, row.length);
    }
  }
  for (const h of L.headings.filter(h => h.name.startsWith('Open · '))) {
    const xs = h.ids.map(id => L.byId[id].cx);
    assert.equal(h.cx, (Math.min(...xs) + Math.max(...xs)) / 2, h.name);
  }
});

test('deductions have room for arrows and stay inside the map', () => {
  for (const row of Object.values(L.rows)) {
    for (const [i, b] of row.entries()) {
      assert.ok(b.x >= 0 && b.x + b.w <= L.W && b.y >= 0 && b.y + b.h <= L.H, b.id);
      if (i) assert.ok(b.x - row[i - 1].x - row[i - 1].w >= 2 * L.G.PAD, b.id);
    }
  }
  assert.ok(Object.values(L.rows).some(row => new Set(row.map(b => b.y)).size > 1));
});

test('each dependency gets a separate port and a clear passage through intermediate rows', () => {
  const taken = new Set();
  const reserve = (x, y) => {
    const key = x + ',' + y;
    assert.ok(!taken.has(key), 'two links share ' + key);
    taken.add(key);
  };
  assert.equal(L.edges.length, nodes.reduce((sum, n) => sum + (n.d || []).length, 0));
  for (const e of L.edges) {
    const a = L.byId[e.from], b = L.byId[e.to];
    reserve(...e.pts[0]);
    reserve(e.tx, b.y);
    if (a.k === 'ax') {
      assert.equal(e.sx, a.side ? a.x : a.x + a.w);
      assert.ok(e.sy > a.y && e.sy < a.y + a.h);
      continue;
    }
    for (let r = a.r + 1; r < b.r; r++) {
      const y = L.rowTop(r) + L.G.NODEH / 2;
      const point = e.pts.find(p => p[1] === y);
      assert.ok(point, e.from + ' > ' + e.to + ' in row ' + r);
      reserve(point[0], y);
    }
  }
});
