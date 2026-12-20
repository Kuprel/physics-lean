const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const layout = require('../layout');
const ctx = vm.createContext({ window: {} });
for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data', 'model', 'registry', 'inputs'])
  vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file + '.js'), 'utf8'), ctx);
const nodes = ctx.window.MAP_NODES;
const record = {};
const L = layout.compute(nodes, { record });

test('published routes reproduce every curve, arrowhead and node from the full layout', () => {
  vm.runInContext(fs.readFileSync(path.join(__dirname, '../routes.js'), 'utf8'), ctx);
  const routes = JSON.parse(JSON.stringify(ctx.window.MAP_ROUTES));
  assert.deepEqual(routes, record);
  assert.deepEqual(layout.compute(nodes, { routes }), L);
  // A plan from a different graph must not affect even one route.
  assert.deepEqual(layout.compute(nodes, {
    routes: { key: routes.key + 1, rows: [], sides: routes.sides }
  }), L);
});

test('three Lean axioms above, constants on the left, physics axioms on the right, questions below', () => {
  const boxes = Object.values(L.byId), logic = boxes.filter(b => b.k === 'logic');
  assert.deepEqual(logic.map(b => b.id), ['l1', 'l2', 'l3']);
  assert.equal(logic[1].cx, L.W / 2);
  assert.equal(logic[0].cx + logic[2].cx, L.W);
  assert.ok(logic.every(b => b.y === logic[0].y));
  assert.ok(boxes.filter(b => b.k !== 'logic').every(b => b.y > logic[0].y + logic[0].h));
  assert.ok(nodes.filter(n => ['logic', 'constant', 'ax'].includes(n.k)).every(n => !n.d?.length));
  const proofs = boxes.filter(b => b.k === 'pr' && !b.openCode);
  const [left, right] = L.sides;
  for (const [side, col] of L.sides.entries()) {
    const kind = side ? 'ax' : 'constant';
    assert.equal(col.length, nodes.filter(n => n.k === kind).length);
    assert.equal(col[0].cy + col.at(-1).cy, L.H);
    col.forEach((b, i) => {
      assert.equal(b.k, kind);
      assert.equal(b.id.split('-')[0], (side ? 'a' : 'c') + (i + 1));
      assert.equal(b.x, col[0].x);
      if (i) assert.ok(col[i - 1].y + col[i - 1].h < b.y);
    });
  }
  assert.ok(proofs.every(b => b.x > left[0].x + left[0].w && b.x + b.w < right[0].x));
  const open = boxes.filter(b => b.openCode).sort((a,b) => a.x - b.x);
  const codes = Object.values(ctx.window.MAP_REGISTRY).filter(s => /^U/.test(s));
  assert.equal(open.length, codes.length);
  assert.deepEqual(open.filter(b => b.k === 'pr').map(b => b.openCode),
    ['U6']);
  assert.equal(open.filter(b => b.k === 'op').length, 31);
  assert.equal(open[0].cx + open.at(-1).cx, L.W);
  open.forEach((b, i) => {
    assert.equal(b.openCode, codes[i]);
    assert.equal(nodes.find(n => n.id === b.id).r, b.r);
    assert.equal(b.y, open[0].y);
    assert.ok(proofs.every(p => p.y + p.h < b.y), b.id);
  });
});

test('M1 through M128 follow the reading order and each proof has one subject heading', () => {
  const codes = new Map(nodes.map(n => [n.id, n.code]));
  const ordered = Object.values(L.rows).flat().filter(b => b.math).map(b => codes.get(b.id));
  assert.deepEqual(ordered, Array.from({ length: 128 }, (_, i) => 'M' + (i + 1)));
  const layers = Object.values(L.rows).filter(row => row.some(b => b.math));
  assert.equal(layers.length, 32);
  for (const row of layers) {
    assert.equal(row.filter(b => b.math).length, 4);
    assert.equal(row.filter(b => codes.get(b.id).startsWith('P')).length, 2);
  }
  // Jump to a section looks up a heading by its name.
  assert.equal(new Set(L.headings.map(h => h.name)).size, L.headings.length);
  const subjects = L.headings.filter(h => !h.openKind).flatMap(h => h.ids);
  assert.deepEqual(subjects.sort(), Array.from(nodes.filter(n => n.k === 'pr' && !n.solved), n => n.id).sort());
});

test('math nodes leave room for the proof links between them', () => {
  const math = Object.values(L.byId).filter(b => b.math);
  for (const a of math) for (const b of math) {
    if (a.r === b.r && a.x < b.x) assert.ok(b.x - a.x - a.w >= 106, a.id);
    if (a.r + 1 === b.r && Math.abs(a.x - b.x) < a.w) assert.ok(b.y - a.y - a.h >= 54, a.id);
  }
});

test('M and P numbers follow proof dependencies within each group', () => {
  const codes = new Map(nodes.map(n => [n.id, n.code]));
  for (const n of nodes.filter(n => /^[MP]/.test(n.code))) {
    for (const id of n.d) {
      const prerequisite = codes.get(id);
      if (prerequisite[0] === n.code[0])
        assert.ok(+prerequisite.slice(1) < +n.code.slice(1), prerequisite + ' must precede ' + n.code);
    }
  }
});

test('physics and math share compact rows with subject headings outside the proofs', () => {
  for (const h of L.headings.filter(h => !h.openKind)) {
    const row = L.rows[h.r];
    assert.ok(h.x + h.w < row[0].x || h.x > row.at(-1).x + row.at(-1).w, h.name);
    const math = row.filter(b => b.math);
    const physics = row.filter(b => !b.math);
    assert.ok(physics.some(p => math[0].cx < p.cx && p.cx < math.at(-1).cx), h.name);
    for (const p of physics) {
      assert.ok(math.some(m => Math.abs(m.cx - p.cx) < 2 * L.G.COLW), p.id);
    }
  }
});

test('mathematics stays central and all questions share one heading', () => {
  const math = nodes.filter(n => n.code.startsWith('M'));
  assert.ok(math.length > 0);
  for (const n of math) {
    const b = L.byId[n.id];
    assert.ok(Math.abs(b.cx - L.W / 2) < L.W / 4, n.id);
    assert.ok(n.d.every(id => L.byId[id].k === 'logic' || L.byId[id].math), n.id);
  }
  for (const row of Object.values(L.rows)) {
    if (row[0].openCode) {
      assert.ok(row.every(b => b.openCode && b.y === row[0].y));
      assert.equal(new Set(row.map(b => b.x)).size, row.length);
    }
  }
  const headings = L.headings.filter(h => h.openKind);
  assert.deepEqual(headings.map(h => h.name), ['Unsolved']);
  assert.equal(headings[0].cx, L.W / 2);
  assert.ok(headings[0].ids.every(id => L.byId[id].y + L.byId[id].h < headings[0].y));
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
    reserve(...e.pts.at(-1));
    if (a.side != null) {
      assert.equal(e.tx, a.side ? b.x + b.w : b.x);
      assert.ok(e.ty > b.y && e.ty < b.y + b.h);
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

// The horizontal routes from physical inputs can span several columns.
// Bound the whole Bézier segment, including the arcs between its waypoints.
test('dependency curves clear every unrelated result', () => {
  function meets(b, curve, depth = 0) {
    if (curve.every(p => p[0] <= b.x) || curve.every(p => p[0] >= b.x + b.w) ||
        curve.every(p => p[1] <= b.y) || curve.every(p => p[1] >= b.y + b.h)) return false;
    if (depth === 12) return true;
    const [p, q, r, s] = curve;
    const mid = (a, z) => [(a[0] + z[0]) / 2, (a[1] + z[1]) / 2];
    const l = mid(p, q), m = mid(q, r), n = mid(r, s);
    const u = mid(l, m), v = mid(m, n), w = mid(u, v);
    return meets(b, [p, l, u, w], depth + 1) || meets(b, [w, v, n, s], depth + 1);
  }
  const boxes = Object.values(L.byId);
  for (const e of L.edges) {
    const commands = e.d.slice(1).split(/[CL]/);
    let p = commands.shift().split(',').map(Number);
    for (const command of commands) {
      const numbers = command.split(',').map(Number);
      assert.ok([2, 6].includes(numbers.length) && numbers.every(Number.isFinite));
      const end = numbers.slice(-2);
      const curve = numbers.length === 2 ? [p, p, end, end] :
        [p, numbers.slice(0, 2), numbers.slice(2, 4), end];
      const xs = curve.map(a => a[0]), ys = curve.map(a => a[1]);
      const x1 = Math.min(...xs), x2 = Math.max(...xs), y1 = Math.min(...ys), y2 = Math.max(...ys);
      for (const b of boxes) {
        if (b.x >= x2 || b.x + b.w <= x1 || b.y >= y2 || b.y + b.h <= y1 ||
            e.from === b.id || e.to === b.id) continue;
        assert.ok(!meets(b, curve), e.from + ' → ' + e.to + ' crosses ' + b.id);
      }
      p = end;
    }
  }
});
