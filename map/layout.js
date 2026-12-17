/* Proof map layout: grid positions to pixels, edge ports, and edge routes that go around boxes.
   Pure functions, shared by the page and by tools/check.js. */
(function (root) {
  const G = { COLW: 200, NODEW: 164, ROWH: 108, NODEH: 68, MX: 42, ROW1_Y: 58, PAD: 10 };

  // Leave a separate caption band above each group of inputs.
  const bands = [3, 5];
  function rowTop(r) {
    return G.ROW1_Y + (r - 1) * G.ROWH + 52 * bands.filter(start => r >= start).length;
  }

  function place(nodes) {
    let maxC = 0, maxR = 0;
    nodes.forEach(n => { maxC = Math.max(maxC, n.c); maxR = Math.max(maxR, n.r); });
    const W = Math.round(G.MX * 2 + maxC * G.COLW + G.NODEW);
    const H = rowTop(maxR) + G.NODEH + 30;
    const byId = {}, rows = {};
    nodes.forEach(n => {
      const b = { x: Math.round(G.MX + n.c * G.COLW), y: rowTop(n.r), w: G.NODEW, h: G.NODEH };
      b.cx = b.x + b.w / 2; b.cy = b.y + b.h / 2; b.id = n.id; b.r = n.r; b.group = n.researchGroup;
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

  // A heading occupies its own cells. Routing and zoom-to-section use the same coordinates.
  const sections = [
    ['Quantum theory', 1.5, 9, 2.45, ['a1-preparation-mixtures', 'a18-transformation-restriction', 'shared-qubit-registers', 'qubit-model-witness', 'finite-quantum-reconstruction']],
    ['Space and time', 14.5, 7, 2.55, ['a19-local-relativity', 'a26-no-arbitrarily-strong-shielding', 'mass-shell']],
    ['Gravity and horizons', 13, 9, 3.35, ['invariant-speed', 'einstein-tensor-conservation', 'jacobson-einstein-equation']],
    ['Particles', 5.65, 12, 1.2, ['lorentz-double-cover', 'massive-particle-representation', 'spin-quantization', 'momentum-frame-equivalence', 'positive-energy-classification']],
    ['Measurement', 0.20, 13, 1.62, ['projective-measurement', 'measurement-disturbance', 'tsirelson-bound', 'singlet-chsh-violation', 'noisy-chsh', 'universal-two-qubit-interactions']],
    ['Quantum fields', 8.1, 13, 2.25, ['joint-momentum-measure', 'positive-energy-spectrum', 'particle-exchange-sign', 'given-free-field-modes', 'fock-creation-annihilation', 'free-lattice-field', 'lattice-dynamics', 'one-particle-sector', 'klein-gordon-packets', 'dirac-packets', 'schrodinger-wave-equation', 'yukawa-range']],
    ['Entropy and heat', 10.65, 13, 2.6, ['locc-entanglement', 'quantum-model-axioms', 'purification', 'gibbs-entropy-maximum', 'thermal-boson-occupation', 'entropy-to-record-count', 'strong-subadditivity']],
    ['Anti-de Sitter space', 15.5, 12, 2.95, ['anti-de-sitter-metric', 'given-ryu-takayanagi', 'given-ads-einstein-equation', 'boundary-stress-to-metric', 'ads-vacuum-energy', 'ads3-vacuum-rigidity']],
    ['Forces', 1.25, 18, 1.4, ['soft-emission-factor', 'free-light-mode', 'flat-spacetime-maxwell', 'einstein-equation-from-action', 'leading-gravity-matter-action']],
    ['QED and atoms', 5, 22, 1.9, ['flat-spacetime-maxwell', 'local-phase-invariance', 'electron-g-factor', 'fine-structure-constant', 'hydrogen-spectrum', 'electron-shells']],
    ['Black holes', 11.6, 21, 2.5, ['einstein-equation-from-action', 'gravitational-resolution-limit', 'given-entropy-flux-bounds', 'light-sheet-record-crossing', 'conditional-area-bound']],
    ['Actions and scales', 6, 26, 3.25, ['spin-two-self-coupling', 'maxwell-action', 'planck-units', 'heavy-mass-expansion', 'collider-gravity-bound']],
    ["Quantum channels", 1.0, 28, 2.75, ["quantum-channel-representations", "quantum-error-correction", "dyson-expansion", "lindblad-dynamics", "quantum-broadcasting", "adiabatic-evolution", "quantum-erasure-capacity", "schumacher-compression"]],
    ["QED and scattering", 4.75, 28, 3.75, ["scattering-flux", "optical-theorem", "perturbative-wick", "ward-takahashi", "klein-nishina", "lepton-scattering", "electromagnetic-form-factors", "qed-renormalization", "soft-infrared", "uehling-potential"]],
    ["Gauge fields", 8.5, 28, 2.75, ["phase-charge", "maxwell-potentials", "yang-mills-equations", "ring-current", "flux-quantization", "gauge-vertices", "hall-conductance", "retarded-maxwell", "brst-identity", "wilson-lattice"]],
    ["Field theory and matter", 12.25, 28, 3.75, ["helicity-parity-pair", "free-dirac-evolution", "fermi-gas-limits", "lattice-ground-state", "quantized-maxwell-field", "dirac-cauchy-flux", "wightman-reconstruction", "massless-scalar-limit", "vacuum-cyclicity", "lattice-vacuum-limit"]],
    ["Geometry and gravity", 16.0, 28, 2.75, ["normal-coordinates", "natural-gravity-tensors", "gravitational-boundary-action", "einstein-initial-data", "adm-mass", "spherical-vacuum", "null-slab-entropy", "schwarzschild-orbits"]],
    ['Matter and charge', 2.3, 26, 2.45, ['charged-species', 'anomaly-traces', 'weak-doublet-charges', 'colour-singlet-charges', 'neutral-yukawa-couplings', 'higgs-potential']]
  ];
  function headings(P) {
    const groups = new Map();
    for (const b of Object.values(P.byId)) {
      if (!b.group) continue;
      if (!groups.has(b.group)) groups.set(b.group, []);
      groups.get(b.group).push(b.id);
    }
    const research = [...groups].map(([name, ids], i) => ['Open · ' + name, 3 * i + 1, 33, 2.85, ids]);
    return [...sections, ...research].map(([name, col, r, room, ids]) => {
      const cx = G.MX + col * G.COLW + G.NODEW / 2, w = room * G.COLW;
      return { id: name, name, ids, r, cx, x: cx - w / 2, y: rowTop(r), w, h: G.NODEH };
    });
  }

  // An overview may omit a direct link only if a longer path remains. Keep
  // the two independent proofs of a result with alternatives separate.
  function shortcuts(nodes, incoming) {
    const above = new Map();
    const premises = new Set(nodes.filter(n => ['as', 'ax'].includes(n.k)).map(n => n.id));
    for (const n of [...nodes].sort((a, b) => a.r - b.r)) {
      const via = new Set(), edges = incoming[n.id] || [];
      if (!n.alternatives) {
        for (const e of edges) for (const id of above.get(e.from) || []) via.add(id);
        for (const e of edges) e.shortcut = via.has(e.from) && !premises.has(e.from) && !e.words;
        for (const e of edges) via.add(e.from);
      }
      above.set(n.id, via);
    }
  }

  // Reserve the middle for a straight continuation and put the branches in
  // destination order on either side. Keep arrowheads clear of corner badges.
  function ports(groups, P, other, key) {
    // Stagger incoming and outgoing branches so two links exchanging
    // columns don't trace the same vertical segment between rows.
    const spacing = key === 'tx' ? 28 : 20;
    for (const [id, edges] of Object.entries(groups)) {
      const b = P.byId[id];
      if (!b.r) continue;
      const target = e => e.lane ?? P.byId[e[other]].cx;
      edges.sort((p, q) => target(p) - target(q) || P.byId[p[other]].r - P.byId[q[other]].r);
      const n = edges.length;
      const mid = edges.findIndex(e => target(e) === b.cx && !e.shortcut);
      const pivot = mid < 0 ? (n - 1) / 2 : mid;
      edges.forEach((e, i) => {
        const count = i < pivot ? pivot : n - 1 - pivot;
        e[key] = Math.round(b.cx + (i - pivot) * Math.min(spacing, (b.w / 2 - 26) / Math.max(count, 1)));
      });
    }
  }

  // A long connection uses one vertical lane through all intermediate rows.
  // Prefer a straight continuation or a lane in the nearest free gutter. Short
  // connections choose first so their local routes stay close to the boxes.
  function lanes(edges, P) {
    const occupied = {}, runs = {}, obstacles = Object.values(P.byId).concat(P.headings);
    function run(r, x, end) {
      if (x !== end) (runs[r] ||= []).push([Math.min(x, end), Math.max(x, end)]);
    }
    const span = e => P.byId[e.to].r - P.byId[e.from].r;
    for (const e of [...edges].sort((a, b) => !!a.shortcut - !!b.shortcut || span(a) - span(b))) {
      const a = P.byId[e.from], b = P.byId[e.to];
      if (span(e) === 1) { run(a.r, e.sx, e.tx); continue; }
      const blocked = obstacles.filter(o => o.r > a.r && o.r < b.r);
      const used = [], cuts = [];
      for (let r = a.r + 1; r < b.r; r++) used.push(...(occupied[r] || []));
      // Only the gaps strictly inside this span must be crossed. The
      // first and last gaps have their own track ordering below.
      for (let r = a.r + 1; r < b.r - 1; r++) cuts.push(...(runs[r] || []));
      let best = Infinity;
      function consider(x) {
        if (!a.r && (x < a.x || x > a.x + a.w)) return;
        if (blocked.some(o => x > o.x - G.PAD && x < o.x + o.w + G.PAD)) return;
        const dx = Math.abs(x - e.sx), dy = Math.abs(x - e.tx);
        let cost = dx + dy + 0.1 * Math.min(dx, dy) + (dx && dy ? 40 : 0);
        if (cost >= best) return;
        for (const v of used) {
          const gap = Math.abs(v - x);
          if (gap < 6) cost += P.W;
          cost += Math.max(0, 9 - gap) * 25;
        }
        if (cost >= best) return;
        // Count crossings on the vertical run and on both horizontal arms.
        // A detour of up to one box height is worth avoiding a crossing.
        for (const [lo, hi] of cuts) if (x > lo && x < hi) cost += G.NODEH;
        for (const v of occupied[a.r] || []) if ((e.sx - v) * (x - v) < 0) cost += G.NODEH;
        for (const v of occupied[b.r] || []) if ((e.tx - v) * (x - v) < 0) cost += G.NODEH;
        if (cost < best) { best = cost; e.lane = x; }
      }
      consider(e.sx); consider(e.tx);
      // Sample across the 16px left between adjacent padded boxes.
      for (let x = 12; x <= P.W - 12; x += 4) consider(x);
      for (let r = a.r + 1; r < b.r; r++) (occupied[r] ||= []).push(e.lane);

      run(a.r, e.sx, e.lane);
      run(b.r - 1, e.lane, e.tx);
    }
  }

  // Allocate horizontal tracks between each pair of rows. Two non-overlapping
  // runs can reuse a track. For a fan, keep the longest run closest to its hub.
  function tracks(edges, P) {
    const gaps = {};
    function add(e, r, x, end, key) {
      if (x === end) return;
      const lo = Math.min(x, end), hi = Math.max(x, end);
      (gaps[r] ||= []).push({ e, key, x, end, lo, hi });
    }
    for (const e of edges) {
      const a = P.byId[e.from], b = P.byId[e.to];
      add(e, a.r, e.sx, e.lane ?? e.tx, 'exit');
      if (e.lane != null) add(e, b.r - 1, e.lane, e.tx, 'entry');
    }
    for (const [r, spans] of Object.entries(gaps)) {
      const y0 = rowTop(+r) + G.NODEH + 10;
      const y1 = rowTop(+r + 1) - 13 - (bands.includes(+r + 1) ? 52 : 0);
      const rows = [];
      const overlap = (p, q) => p.lo < q.hi + 9 && q.lo < p.hi + 9;
      const inside = (x, s) => x > s.lo && x < s.hi;
      // Crossings when a is above b occur at the start of b or the end of a.
      // A shared vertical segment is harder to follow than a crossing.
      const crosses = (a, b) => Math.abs(a.end - b.x) < 5 ? 10 : Number(inside(b.x, a)) + Number(inside(a.end, b));
      spans.sort((a, b) => (a.hi - a.lo) - (b.hi - b.lo));
      for (const s of spans) {
        let best = Infinity, at = 0, insert = true;
        for (let i = 0; i <= rows.length; i++) {
          const reuse = rows[i] && !rows[i].some(t => overlap(t, s));
          let cost = reuse ? 0 : 1.5;
          rows.forEach((row, j) => row.forEach(t => {
            cost += j < i ? crosses(t, s) : crosses(s, t);
          }));
          if (cost < best) { best = cost; at = i; insert = !reuse; }
        }
        if (insert) rows.splice(at, 0, [s]); else rows[at].push(s);
      }
      const step = Math.min(9, (y1 - y0) / Math.max(1, rows.length - 1));
      rows.forEach((row, i) => row.forEach(s => {
        s.e[s.key] = Math.round((y0 + y1 + step * (2 * i - rows.length + 1)) * 50) / 100;
      }));
    }
  }

  // Rounded elbows stay within the reserved clearance on both incident runs.
  function route(e, P) {
    const a = P.byId[e.from], b = P.byId[e.to];
    const pts = [[e.sx, a.y + a.h]];
    if (e.exit != null) pts.push([e.sx, e.exit], [e.lane ?? e.tx, e.exit]);
    if (e.entry != null) pts.push([e.lane, e.entry], [e.tx, e.entry]);
    pts.push([e.tx, b.y]);
    e.pts = pts;
    const tip = b.y, path = pts.slice(0, -1).concat([[e.tx, tip - 5]]);
    let d = 'M' + path[0];
    const dist = (p, q) => Math.abs(p[0] - q[0]) + Math.abs(p[1] - q[1]);
    for (let i = 1; i < path.length - 1; i++) {
      const p = path[i], a = path[i - 1], b = path[i + 1];
      const radius = Math.min(8, dist(p, a) / 2, dist(p, b) / 2);
      const toward = q => p.map((v, j) => +(v + Math.sign(q[j] - v) * radius).toFixed(2));
      d += 'L' + toward(a) + 'Q' + p + ' ' + toward(b);
    }
    e.d = d + 'L' + path[path.length - 1];
    e.head = [[e.tx, tip], [e.tx - 3.5, tip - 7], [e.tx + 3.5, tip - 7]].join(' ');
  }

  function compute(nodes) {
    const P = place(nodes), edges = parseEdges(nodes);
    P.headings = headings(P);
    const inc = {}, out = {};
    for (const e of edges) {
      (inc[e.to] ||= []).push(e);
      (out[e.from] ||= []).push(e);
    }
    shortcuts(nodes, inc);
    ports(inc, P, 'from', 'tx');
    ports(out, P, 'to', 'sx');
    lanes(edges, P);
    // Sort again by the actual lanes to avoid crossings just outside a box.
    ports(inc, P, 'from', 'tx');
    ports(out, P, 'to', 'sx');
    tracks(edges, P);
    edges.forEach(e => route(e, P));
    return { ...P, edges, G, rowTop };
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
