/* Proof map layout: grid positions to pixels, edge ports, and edge routes that go around boxes.
   Pure functions, shared by the page and by tools/check.js. */
(function (root) {
  const G = { COLW: 160, NODEW: 144, ROWH: 96, NODEH: 58, MX: 28, BANNER_Y: 22, BANNER_H: 38, ROW1_Y: 118, PAD: 9 };

  function rowTop(r) { return r === 0 ? G.BANNER_Y : G.ROW1_Y + (r - 1) * G.ROWH; }

  function place(nodes) {
    let maxC = 0, maxR = 0;
    nodes.forEach(n => { if (!n.span) maxC = Math.max(maxC, n.c); maxR = Math.max(maxR, n.r); });
    const W = Math.round(G.MX * 2 + maxC * G.COLW + G.NODEW);
    const H = rowTop(maxR) + G.NODEH + 30;
    const byId = {}, rows = {};
    nodes.forEach(n => {
      const b = n.span
        ? { x: G.MX, y: rowTop(0), w: W - 2 * G.MX, h: G.BANNER_H }
        : { x: Math.round(G.MX + n.c * G.COLW), y: rowTop(n.r), w: G.NODEW, h: G.NODEH };
      b.cx = b.x + b.w / 2; b.cy = b.y + b.h / 2; b.id = n.id; b.r = n.r;
      byId[n.id] = b;
      (rows[n.r] = rows[n.r] || []).push(b);
    });
    Object.keys(rows).forEach(r => rows[r].sort((a, b) => a.x - b.x));
    return { byId, rows, W, H };
  }

  function parseEdges(nodes) {
    const out = [];
    nodes.forEach(n => (n.d || []).forEach(s => {
      const words = s.slice(-1) === '~';
      out.push({ from: words ? s.slice(0, -1) : s, to: n.id, words: words });
    }));
    return out;
  }

  /* The curve between two waypoints: it leaves and arrives vertically. */
  function handle(p, q) { return Math.min(Math.abs(q[1] - p[1]) * 0.5, 34); }
  function curvePoint(p, q, t) {
    const h = handle(p, q), u = 1 - t;
    const c1 = [p[0], p[1] + h], c2 = [q[0], q[1] - h];
    return [u * u * u * p[0] + 3 * u * u * t * c1[0] + 3 * u * t * t * c2[0] + t * t * t * q[0],
      u * u * u * p[1] + 3 * u * u * t * c1[1] + 3 * u * t * t * c2[1] + t * t * t * q[1]];
  }

  /* Is that curve clear of every box, apart from the two it joins? */
  function curveClear(p, q, P, skip) {
    const steps = Math.max(12, Math.round((Math.abs(q[0] - p[0]) + Math.abs(q[1] - p[1])) / 9));
    for (let i = 0; i <= steps; i++) {
      const pt = curvePoint(p, q, i / steps);
      for (const r in P.rows) {
        const top = rowTop(+r), bot = top + (+r === 0 ? G.BANNER_H : G.NODEH);
        if (pt[1] < top - G.PAD || pt[1] > bot + G.PAD) continue;
        for (const b of P.rows[r]) {
          if (skip[b.id]) continue;
          if (pt[0] > b.x - G.PAD && pt[0] < b.x + b.w + G.PAD) return false;
        }
      }
    }
    return true;
  }

  /* Nearest x to `x` that is not inside any box of the row (with padding). */
  function freeX(x, boxes, toward) {
    const inside = v => boxes.find(b => v > b.x - G.PAD - 2 && v < b.x + b.w + G.PAD + 2);
    if (!inside(x)) return x;
    let left = x, right = x, hit;
    while ((hit = inside(left))) left = hit.x - G.PAD - 8;
    while ((hit = inside(right))) right = hit.x + hit.w + G.PAD + 8;
    const dl = x - left, dr = right - x;
    if (Math.abs(dl - dr) < 24) return toward < x ? left : right;
    return dl < dr ? left : right;
  }

  function route(e, P) {
    const a = P.byId[e.from], b = P.byId[e.to];
    const start = [e.sx, a.y + a.h], end = [e.tx, b.y];
    const skip = {}; skip[a.id] = 1; skip[b.id] = 1;
    let pts = [start];
    for (let r = a.r + 1; r < b.r; r++) {
      const top = rowTop(r), bot = top + G.NODEH, yc = (top + bot) / 2;
      const t = (yc - start[1]) / (end[1] - start[1]);
      const x = freeX(start[0] + (end[0] - start[0]) * t, P.rows[r] || [], end[0]);
      pts.push([x, top - G.PAD - 4], [x, bot + G.PAD + 4]);
    }
    pts.push(end);
    /* Drop every waypoint the route does not need. */
    let changed = true;
    while (changed) {
      changed = false;
      for (let i = 1; i < pts.length - 1; i++) {
        if (curveClear(pts[i - 1], pts[i + 1], P, skip)) { pts.splice(i, 1); changed = true; break; }
      }
    }
    return pts;
  }

  /* The path through the waypoints, and the arrowhead at its end. Routes always arrive from above. */
  function pathOf(pts) {
    const tip = pts[pts.length - 1];
    const p = pts.slice(0, -1).concat([[tip[0], tip[1] - 5]]);
    const f = v => v.toFixed(1);
    let d = 'M' + f(p[0][0]) + ' ' + f(p[0][1]);
    for (let i = 1; i < p.length; i++) {
      const A = p[i - 1], B = p[i], h = handle(A, B);
      d += ' C' + f(A[0]) + ' ' + f(A[1] + h) + ' ' + f(B[0]) + ' ' + f(B[1] - h) + ' ' + f(B[0]) + ' ' + f(B[1]);
    }
    const head = [[tip[0], tip[1]], [tip[0] - 3.7, tip[1] - 7.5], [tip[0] + 3.7, tip[1] - 7.5]]
      .map(q => f(q[0]) + ',' + f(q[1])).join(' ');
    return { d: d, head: head };
  }

  function compute(nodes) {
    const P = place(nodes), edges = parseEdges(nodes);
    const inc = {}, out = {};
    edges.forEach(e => { (inc[e.to] = inc[e.to] || []).push(e); (out[e.from] = out[e.from] || []).push(e); });
    const spread = (box, i, n) => n === 1 ? box.cx : box.x + box.w * (0.2 + 0.6 * i / (n - 1));
    Object.keys(inc).forEach(id => {
      const b = P.byId[id];
      inc[id].sort((p, q) => P.byId[p.from].cx - P.byId[q.from].cx || P.byId[q.from].r - P.byId[p.from].r);
      inc[id].forEach((e, i) => { e.tx = spread(b, i, inc[id].length); });
    });
    Object.keys(out).forEach(id => {
      const b = P.byId[id];
      out[id].sort((p, q) => P.byId[p.to].cx - P.byId[q.to].cx);
      out[id].forEach((e, i) => {
        /* The banner drops a straight line onto each box that rests on it. */
        e.sx = b.r === 0 ? e.tx : spread(b, i, out[id].length);
      });
    });
    edges.forEach(e => {
      e.pts = route(e, P);
      const g = pathOf(e.pts);
      e.d = g.d; e.head = g.head;
    });
    return { W: P.W, H: P.H, byId: P.byId, rows: P.rows, edges: edges, G: G, rowTop: rowTop, curveClear: curveClear };
  }

  const api = { compute: compute, G: G, rowTop: rowTop };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  root.MapLayout = api;
})(typeof window !== 'undefined' ? window : globalThis);
