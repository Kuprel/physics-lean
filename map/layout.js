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

  /* The curve between two waypoints: it leaves and arrives vertically. `hs` gives other handles, for a
     curve on its own track. */
  function handle(p, q) { return Math.min(Math.abs(q[1] - p[1]) * 0.5, 34); }
  function curvePoint(p, q, t, hs) {
    const h = handle(p, q), u = 1 - t;
    const c1 = [p[0], p[1] + (hs ? hs[0] : h)], c2 = [q[0], q[1] - (hs ? hs[1] : h)];
    return [u * u * u * p[0] + 3 * u * u * t * c1[0] + 3 * u * t * t * c2[0] + t * t * t * q[0],
      u * u * u * p[1] + 3 * u * u * t * c1[1] + 3 * u * t * t * c2[1] + t * t * t * q[1]];
  }

  /* Is that curve clear of every box, apart from the two it joins? */
  function curveClear(p, q, P, skip, hs) {
    const steps = Math.max(12, Math.round((Math.abs(q[0] - p[0]) + Math.abs(q[1] - p[1])) / 9));
    for (let i = 0; i <= steps; i++) {
      const pt = curvePoint(p, q, i / steps, hs);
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

  /* Arrows that pass a row through the same gap would share one vertical run and could not be told
     apart. Each gets its own lane, LANE apart, in the order of where it comes from and goes to, so the
     lanes do not cross. A lane that would bring its curves onto a box keeps the shared run. */
  const LANE = 7;
  function lanes(edges, P) {
    const runs = {};
    edges.forEach(e => {
      for (let i = 1; i + 1 <= e.pts.length - 2; i++) {
        const a = e.pts[i], b = e.pts[i + 1];
        if (a[0] !== b[0] || b[1] - a[1] !== G.NODEH + 2 * (G.PAD + 4)) continue;
        const r = Math.round((a[1] + G.PAD + 4 - G.ROW1_Y) / G.ROWH) + 1;
        (runs[r] = runs[r] || []).push({ e: e, i: i, x: a[0] });
      }
    });
    Object.keys(runs).forEach(r => {
      const list = runs[r].sort((p, q) => p.x - q.x), boxes = P.rows[r] || [];
      for (let s = 0; s < list.length;) {
        let t = s + 1;
        while (t < list.length && list[t].x - list[t - 1].x < LANE) t++;
        const group = list.slice(s, t);
        s = t;
        if (group.length < 2) continue;
        const base = group.reduce((sum, g) => sum + g.x, 0) / group.length;
        let lo = -Infinity, hi = Infinity;
        boxes.forEach(b => {
          if (b.x + b.w <= base) lo = Math.max(lo, b.x + b.w + G.PAD + 1);
          else if (b.x >= base) hi = Math.min(hi, b.x - G.PAD - 1);
        });
        const order = g => { const p = g.e.pts; return p[g.i - 1][0] + p[g.i + 2][0]; };
        group.sort((p, q) => order(p) - order(q));
        const span = (group.length - 1) * LANE;
        const step = hi - lo < span ? (hi - lo) / (group.length - 1) : LANE;
        const first = Math.min(Math.max(base - (group.length - 1) * step / 2, lo), hi - (group.length - 1) * step);
        let last = -Infinity;
        group.forEach((g, j) => {
          const want = Math.min(hi, Math.max(first + j * step, last + step)), p = g.e.pts, old = p[g.i][0];
          const skip = {}; skip[g.e.from] = 1; skip[g.e.to] = 1;
          const fits = x => { p[g.i][0] = x; p[g.i + 1][0] = x; return curveClear(p[g.i - 1], p[g.i], P, skip) && curveClear(p[g.i + 1], p[g.i + 2], P, skip); };
          if (![want, (want + old) / 2, want + step / 2, want - step / 2].some(fits)) fits(old);
          last = p[g.i][0];
        });
      }
    });
  }

  /* Long, shallow arrows between neighboring rows that fan out of one box (or into one box) would run on
     top of each other across the gap. Each gets its own track: the one going farthest runs nearest the
     box it shares, the nearest one farthest from it, so the fan does not cross itself. On track t the long
     run of the curve sits that far down the gap, from 0 at the top to 1 at the bottom. A track that would
     bring the curve near a box moves toward the middle. */
  function trackHandles(p, q, track) { const dy = q[1] - p[1]; return [4 + track * (dy - 10), dy - 4 - track * (dy - 10)]; }
  function tracks(edges, P) {
    const wide = e => {
      const a = P.byId[e.from], b = P.byId[e.to];
      if (e.pts.length !== 2 || b.r - a.r !== 1) return 0;
      const dx = e.pts[1][0] - e.pts[0][0], dy = e.pts[1][1] - e.pts[0][1];
      return Math.abs(dx) > 2.5 * dy ? Math.sign(dx) : 0;
    };
    const fans = (keyOf, near) => {
      const groups = {};
      edges.forEach(e => { const s = wide(e); if (s && e.track == null) (groups[keyOf(e) + s] = groups[keyOf(e) + s] || []).push(e); });
      Object.keys(groups).forEach(k => {
        const g = groups[k];
        if (g.length < 2) return;
        g.sort((p, q) => Math.abs(p.pts[1][0] - p.pts[0][0]) - Math.abs(q.pts[1][0] - q.pts[0][0]));
        g.forEach((e, i) => {
          const u = i / (g.length - 1), t = near ? 0.75 - 0.5 * u : 0.25 + 0.5 * u;
          const skip = {}; skip[e.from] = 1; skip[e.to] = 1;
          const end = [e.pts[1][0], e.pts[1][1] - 5];
          const fit = [t, (2 * t + 0.5) / 3, (t + 1) / 3].find(v => curveClear(e.pts[0], end, P, skip, trackHandles(e.pts[0], end, v)));
          if (fit != null) e.track = fit;
        });
      });
    };
    fans(e => e.from, true);
    fans(e => e.to, false);
  }

  /* The path through the waypoints, and the arrowhead at its end. Routes always arrive from above. */
  function pathOf(pts, track) {
    const tip = pts[pts.length - 1];
    const p = pts.slice(0, -1).concat([[tip[0], tip[1] - 5]]);
    const f = v => v.toFixed(1);
    let d = 'M' + f(p[0][0]) + ' ' + f(p[0][1]);
    for (let i = 1; i < p.length; i++) {
      const A = p[i - 1], B = p[i], h = handle(A, B);
      const hs = track == null ? [h, h] : trackHandles(A, B, track), ha = hs[0], hb = hs[1];
      d += ' C' + f(A[0]) + ' ' + f(A[1] + ha) + ' ' + f(B[0]) + ' ' + f(B[1] - hb) + ' ' + f(B[0]) + ' ' + f(B[1]);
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
    edges.forEach(e => { e.pts = route(e, P); });
    lanes(edges, P);
    tracks(edges, P);
    edges.forEach(e => {
      const g = pathOf(e.pts, e.track);
      e.d = g.d; e.head = g.head;
    });
    return { W: P.W, H: P.H, byId: P.byId, rows: P.rows, edges: edges, G: G, rowTop: rowTop, curveClear: curveClear };
  }

  /* The short name a box shows when the map is too far out for its label: one line, or two lines broken
     at a space, at a soft hyphen (U+00AD, shown as '-' at the break and dropped elsewhere) or after a
     hyphen in a name of one word. width(t) is the width of t at a 1px font. Two lines stand close, LH
     apart, and fill the height of the box. One line may run nearly the width of the box, but less in an
     open box, whose round ends and '?' badge come in further (W1OP); two lines keep clear of the corner
     badge and +N tag. The map draws every name at one shared size, so each name must fit at MIN map px
     or more: about 6 screen px at the fit zoom of a 1536x730 window, a 1920x1080 laptop at 125% scaling. */
  const NAME = { W1: G.NODEW - 10, W1OP: G.NODEW - 34, W2: G.NODEW - 28, ONE: 34, TWO: (G.NODEH - 7) / 1.86, LH: 0.92, MIN: 25.6 };
  const SHY = '­';
  /* The largest size of each form: one line, and the best break into two. fs is the larger of the two. */
  function nameFit(text, width, kind) {
    const flat = text.split(SHY).join(''), w1 = kind === 'op' ? NAME.W1OP : NAME.W1;
    const one = { fs: Math.min(NAME.ONE, w1 / width(flat)), lines: [flat] };
    let two = null;
    const words = flat.includes(' ');
    for (let i = 1; i < text.length; i++) {
      const cut = text[i] === ' ' ? [text.slice(0, i), text.slice(i + 1)]
        : text[i] === SHY ? [text.slice(0, i) + '-', text.slice(i + 1)]
        : !words && text[i - 1] === '-' ? [text.slice(0, i), text.slice(i)] : null;
      if (!cut) continue;
      const lines = cut.map(t => t.split(SHY).join(''));
      if (!lines[0].trim() || !lines[1].trim()) continue;
      const w = Math.max(width(lines[0]), width(lines[1]));
      if (!two || w < two.w) two = { w: w, lines: lines };
    }
    if (two) two = { fs: Math.min(NAME.TWO, NAME.W2 / two.w), lines: two.lines };
    return { fs: Math.max(one.fs, two ? two.fs : 0), one: one, two: two,
      lines: two && two.fs > one.fs ? two.lines : one.lines };
  }
  /* The lines of a name drawn at size fs: one line if it fits, else two. */
  function nameLines(fit, fs) { return fit.one.fs >= fs || !fit.two ? fit.one.lines : fit.two.lines; }

  const api = { compute: compute, G: G, rowTop: rowTop, NAME: NAME, nameFit: nameFit, nameLines: nameLines };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  root.MapLayout = api;
})(typeof window !== 'undefined' ? window : globalThis);
