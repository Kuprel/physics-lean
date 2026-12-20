/* Proof map layout: layered placement and curved links around results and headings.
   Pure functions, shared by the page and by tools/check.js. */
(function (root) {
  // Leave room for the upright Constants and Physics Axioms headings.
  const labelSpace = 480;
  const G = { COLW: 312, NODEW: 178, ROWH: 144, NODEH: 72, MX: 420 + labelSpace, ROW1_Y: 352, PAD: 19,
    SIDE: 334 + labelSpace, AXW: 196, AXH: 104, MARGIN: 138 + labelSpace };

  // More room for links that fan out from the axioms and the main results.
  // The open problems have no incoming arrows and can sit closer together.
  function rowTop(r) {
    if (r === 0) return 36;
    return G.ROW1_Y + (r - 1) * G.ROWH + 55 * Math.min(3, Math.max(0, r - 2));
  }

  function place(nodes) {
    let maxC = 0, maxR = 0;
    nodes.forEach(n => {
      if (n.k === 'op') return;
      maxC = Math.max(maxC, n.c);
      maxR = Math.max(maxR, n.r);
    });
    // Allow space for both the mathematical results and the physical
    // applications on either side of them. Keep the lower rows centered.
    const insetPr = nodes.some(n => n.mathReview) ? Math.max(0, (13 - maxC) / 2) : 0;
    maxC += 2 * insetPr;
    const W = Math.round(G.MX * 2 + maxC * G.COLW + G.NODEW);
    // Center one row of questions in registry order, with its label underneath.
    const numbered = (a, b) => +(a.code || '').slice(1) - +(b.code || '').slice(1);
    const logic = nodes.filter(n => n.k === 'logic').sort(numbered);
    const questions = nodes.filter(n => n.k === 'op').sort(numbered);
    const openRow = maxR + 2;
    const step = Math.min(G.NODEW + 44, W / Math.max(1, questions.length));
    const slots = new Map(questions.map((n, i) =>
      [n.id, (W - G.NODEW) / 2 + (i - (questions.length - 1) / 2) * step]));
    const H = rowTop(questions.length ? openRow + 1 : maxR) + G.NODEH + 30;
    const byId = {}, rows = {}, sides = [[], []];
    const inset = { pr: insetPr };
    nodes.forEach(n => {
      const slot = slots.get(n.id);
      const r = slot != null ? openRow : n.r;
      const x = slot ?? Math.round(G.MX + (n.c + (inset[n.k] || 0)) * G.COLW);
      const b = { x, y: rowTop(r), w: G.NODEW, h: G.NODEH };
      if (slot != null) {
        // Match the axiom tag height at Fit scale without moving the row.
        b.h = G.AXH;
        b.y -= (b.h - G.NODEH) / 2;
        b.openCode = n.code;
        b.openKind = 'op';
        b.group = 'Unsolved';
      } else if (n.k === 'logic') {
        const i = logic.indexOf(n);
        b.w = G.AXW; b.h = G.AXH;
        b.x = (W - b.w) / 2 + (i - (logic.length - 1) / 2) * (b.w + 2 * G.PAD);
        b.y = 148;
      } else if (n.k === 'ax' || n.k === 'constant') {
        b.side = n.k === 'ax' ? 1 : 0;
        b.w = G.AXW; b.h = G.AXH;
        b.x = b.side ? W - G.MARGIN - b.w : G.MARGIN;
        sides[b.side].push(b);
      }
      b.cx = b.x + b.w / 2; b.cy = b.y + b.h / 2; b.id = n.id; b.r = r; b.k = n.k;
      b.math = !!n.mathReview;
      byId[n.id] = b;
      if (b.side == null) (rows[r] = rows[r] || []).push(b);
    });
    for (const column of sides) {
      const number = b => parseInt(b.id.slice(1), 10);
      column.sort((a, b) => number(a) - number(b));
      column.forEach((b, i) => {
        b.cy = H / 2 + (i - (column.length - 1) / 2) * (b.h + 2 * G.PAD);
        b.y = b.cy - b.h / 2;
      });
    }
    Object.keys(rows).forEach(r => rows[r].sort((a, b) => a.x - b.x));
    return { byId, rows, W, H, inset, sides, maxR };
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
    ['Operators', 2, 1, ['hermitian-spectral-theorem', 'invariant-inner-product', 'gram-extension', 'stone-von-neumann', 'orthogonal-mixture', 'unitary-logarithm', 'positive-trace-pairing', 'multiplicative-power-law']],
    ['Dynamics', 11, 2, ['stone-unitary-group', 'weyl-propagator', 'stationary-clock-test', 'dyson-convergence', 'schrodinger-wave-equation', 'lindblad-dynamics', 'from-clock-readings', 'schrodinger-evolution']],
    ['Entropy', 2, 3, ['spectral-entropy', 'relative-entropy-positive', 'matrix-strong-subadditivity', 'shannon-maximum', 'matrix-purification', 'quantum-free-energy', 'equal-trace-entropies', 'strong-subadditivity', 'gibbs-entropy-maximum']],
    ['Clocks', 2, 4, ['probability-clock', 'event-reconstruction']],
    ['Quantum states', 11, 4, ['bit-state-ball', 'bloch-ball-qubit', 'two-qubits', 'finite-quantum-reconstruction', 'positive-differences', 'three-dimensional-bit-ball', 'deterministic-reference', 'pair-gate-routing', 'unitary-controls', 'shared-qubit-registers', 'qubit-register-reconstruction']],
    ['Channels', 2, 5, ['quantum-channel-representations', 'schumacher-compression', 'quantum-error-correction', 'holevo-bound', 'quantum-pinsker']],
    ['Measurement', 11, 6, ['pair-trace-rule', 'uncertainty-relation', 'projective-measurement', 'perfect-readout-capacity', 'pair-control-extension']],
    ['Correlations', 2, 7, ['classical-chsh', 'singlet-chsh-violation', 'no-signalling', 'tsirelson-bound', 'locc-entanglement', 'quantum-broadcasting', 'gisin-theorem']],
    ['Spacetime', 11, 8, ['affine-lorentz-transformations', 'repeatability-positivity', 'mass-shell', 'lorentz-double-cover', 'minkowski-polarization', 'forward-influence-cone', 'inertial-frame-action', 'positive-energy-spectrum']],
    ['Quantum fields', 2, 9, ['fock-commutator', 'wightman-reconstruction', 'vacuum-cyclicity', 'quartic-scalar-field', 'dirac-clifford', 'quantized-maxwell-field', 'detector-covariance']],
    ['Particles', 11, 10, ['spin-quantization', 'pauli-exclusion', 'massive-little-group', 'free-spin-statistics', 'positive-energy-classification', 'joint-momentum-measure', 'particle-representation-equivalence', 'general-spin-statistics', 'kitaev-supersymmetry-restoration']],
    ['QED', 2, 11, ['spacelike-commutation', 'quantum-electrodynamics', 'one-photon-coulomb-law', 'hydrogen-spectrum', 'massless-mode-criterion', 'free-light-mode', 'electric-repulsion-gravitational-attraction', 'fine-structure-constant']],
    ['Geometry', 11, 12, ['levi-civita', 'contracted-bianchi', 'stationary-integrals', 'euler-lagrange-noether', 'bianchi-identities']],
    ['Electroweak', 2, 13, ['higgs-potential', 'electroweak-masses-and-mixing', 'anomaly-traces', 'charge-quantization-from-anomalies', 'gauge-anomaly-cancellation']],
    ['Matrix models', 11, 13, ['oscillator-unitary', 'bmn-two-loop']],
    ['Gauge fields', 2, 14, ['charge-conservation', 'yang-mills-equations', 'hall-conductance', 'wilson-lattice', 'ward-takahashi']],
    ['Gravity', 11, 15, ['natural-gravity-tensors', 'einstein-tensor-conservation', 'einstein-equation-from-action', 'spherical-vacuum', 'geodesic-motion', 'lorentz-force', 'universal-gravitational-coupling']],
    ['Black holes', 2, 16, ['raychaudhuri', 'hawking-temperature', 'black-hole-area-entropy', 'jacobson-einstein-equation', 'btz-state-count']],
    ['Area bounds', 11, 16, ['light-sheet-entropy-bound', 'entropy-to-record-count', 'quantum-area-bound', 'trace-decoupling']],
    ['Tidal probes', 2, 18, ['orbit-metric', 'crossing-stress', 'quantum-clock-feedback']],
    ['Holography', 11, 18, ['ryu-takayanagi', 'boundary-privacy', 'holographic-entropy']],
    ['Duality', 2, 19, ['vacuum-dictionary', 'euclidean-reconstruction', 'finite-holography']],
    ['Waves', 2, 20, ['position-momentum-uncertainty', 'adiabatic-evolution', 'unitary-schrodinger']],
    ['Qubit gates', 11, 20, ['universal-two-qubit-interactions', 'two-qubit-reversible-group', 'quantum-reconstruction-model']],
    ['Entanglement', 2, 21, ['schmidt-majorization', 'werner-pair-separability']],
    ['Information', 11, 21, ['fano-inequality', 'entropy-continuity', 'fidelity-contraction', 'entropic-uncertainty', 'pure-zhang-yeung']],
    ['Planck scales', 2, 22, ['planck-units', 'planck-energy', 'horizon-qubit-scale', 'collider-response-scale']],
    ['Recovery', 11, 22, ['relative-entropy-data-processing', 'petz-recovery', 'quantum-erasure-capacity']],
    ['Statistics', 2, 23, ['boltzmann-entropy-production', 'fock-occupation-basis', 'projective-poincare-lift', 'half-integer-helicity', 'particle-exchange-classification']],
    ['Electrons', 2, 24, ['free-dirac-evolution', 'electron-shells', 'electron-g-factor']],
    ['Scattering', 11, 24, ['optical-theorem', 'perturbative-wick', 'klein-nishina']],
    ['Gauge theory', 11, 25, ['retarded-maxwell', 'light-ray-geodesics', 'flux-quantization', 'brst-identity', 'wilson-area-expansion']],
    ['Relativity', 2, 26, ['gravitational-boundary-action', 'physical-wave-polarizations']],
    ['Schwarzschild', 11, 26, ['schwarzschild-vacuum', 'schwarzschild-radius', 'schwarzschild-photon-sphere', 'light-bending', 'perihelion-advance']],
    ['Null surfaces', 2, 27, ['null-geodesic-deviation', 'horizon-temperature', 'kms-boundary-condition', 'bekenstein-bound', 'diagonal-null-energy', 'stationary-null-focusing']],
    ['AdS and codes', 11, 28, ['rotating-btz-black-hole', 'brown-henneaux-central-charge', 'holographic-relative-entropy', 'edge-dimension', 'droplet-reconstruction']]
  ];
  function headings(P) {
    const groups = new Map();
    for (const b of Object.values(P.byId)) {
      if (!b.group) continue;
      if (!groups.has(b.group)) groups.set(b.group, []);
      groups.get(b.group).push(b.id);
    }
    const heading = (name, ids, r, cx, w) =>
      ({ id: name, name, ids, r, cx, x: cx - w / 2, y: rowTop(r), w, h: G.NODEH });
    // Reserve enough space for readable subject headings at overview scale.
    const subjects = sections.map(([name, col, r, ids]) =>
      heading(name, ids, r, G.MX + (col + P.inset.pr) * G.COLW + G.NODEW / 2, 680));
    for (const [name, ids] of groups) {
      const xs = ids.map(id => P.byId[id].cx);
      const left = Math.min(...xs), right = Math.max(...xs);
      const first = P.byId[ids[0]];
      subjects.push({ ...heading(name, ids, first.r + 1, (left + right) / 2, right - left + G.NODEW),
        openKind: first.openKind });
    }
    return subjects;
  }

  // An overview may omit a direct link only if a longer path remains. Keep
  // the two independent proofs of a result with alternatives separate.
  function shortcuts(nodes, incoming) {
    const above = new Map();
    const premises = new Set(nodes.filter(n => ['as', 'ax', 'constant'].includes(n.k)).map(n => n.id));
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

  // The first deductions span the whole width, before the subject columns
  // begin. Move them into the slots nearest their inputs and uses.
  function orderInputs(P, inc, out) {
    // Penalize a long horizontal jump most when the rows are close.
    function cost(b, x) {
      const span = n => (n.cx - x) ** 2 / Math.max(G.ROWH, Math.abs(n.cy - b.cy));
      let sum = 0;
      for (const e of inc[b.id] || []) sum += span(P.byId[e.from]);
      for (const e of out[b.id] || []) sum += span(P.byId[e.to]);
      return sum;
    }
    for (const r of [3, 4, 5, 4, 3]) {
      const row = P.rows[r];
      if (!row || row.some(b => b.k === 'ax' || b.k === 'op')) continue;
      for (let i = 0; i < row.length; i++) {
        for (let j = i + 1; j < row.length; j++) {
          const a = row[i], b = row[j];
          if (a.math || b.math) continue;
          if (cost(a, b.cx) + cost(b, a.cx) + 8 >= cost(a, a.cx) + cost(b, b.cx)) continue;
          [a.x, b.x] = [b.x, a.x];
          [a.cx, b.cx] = [b.cx, a.cx];
          [row[i], row[j]] = [b, a];
        }
      }
    }
  }

  // Reserve a central span for the mathematics in each layer. Split the
  // remaining results and headings where they fit with the least sideways
  // movement. Preserve subject order and space for arrows between boxes.
  function centerMath(P, boxes) {
    const core = boxes.filter(b => b.math);
    if (!core.length) return;
    const rest = boxes.filter(b => !b.math);
    const gap = 58, margin = G.SIDE + 48, middle = P.W / 2;
    // Draw the first rows in toward L1–L3 and taper the last few rows
    // above the questions. Keep the middle open for the subject headings.
    const r = core[0].r;
    const taper = Math.max(0, (5 - r) / 4, (6 - (P.maxR - r)) / 10);
    const pitch = Math.max(G.NODEW + gap, G.COLW + 31 * Math.sin(r * 1.7) - 104 * taper);
    const half = ((core.length - 1) * pitch + G.NODEW) / 2;
    const desired = middle + 146 * Math.sin(r * 1.16);
    const width = list => list.reduce((s, b) => s + b.w + gap, 0);
    let split, center, score = Infinity;
    for (let i = 0; i <= rest.length; i++) {
      const left = margin + width(rest.slice(0, i)) + half;
      const right = P.W - margin - width(rest.slice(i)) - half;
      if (left > right) continue;
      const x = Math.max(left, Math.min(right, desired));
      const cost = 3 * Math.abs(x - desired) + rest.reduce((sum, b, j) =>
        sum + Math.max(0, j < i ? b.cx - middle : middle - b.cx), 0);
      if (cost < score) { score = cost; split = i; center = x; }
    }
    if (split == null) throw Error('No space for the mathematical results in row ' + r);
    const put = (b, x) => { b.x = Math.round(x); b.cx = b.x + b.w / 2; };
    core.forEach((b, i) => put(b, center - half + i * pitch));
    function spread(list, start, end, home) {
      const spare = end - start - width(list) + gap;
      let x = start;
      list.forEach((b, i) => {
        const position = Math.max(0, Math.min(1, (b.cx - home) / (middle - margin)));
        const base = 0.6 * position + 0.4 * (i + 0.5) / list.length;
        const weight = base + 0.88 * taper * ((home === margin ? 1 : 0) - base);
        put(b, x + spare * weight);
        x += b.w + gap;
      });
    }
    spread(rest.slice(0, split), margin, center - half - gap, margin);
    spread(rest.slice(split), center + half + gap, P.W - margin, middle);
  }

  // The hand-placed rows define the reading order. Pull each result a little
  // toward its neighbours, keeping the foundations and research tables rigid.
  function arrange(P, edges) {
    const layers = {};
    for (const b of [...Object.values(P.byId), ...P.headings])
      if (b.side == null) (layers[b.r] ||= []).push(b);
    const pull = {};
    function attract(a, b) {
      const p = pull[a.id] ||= { x: 0, y: 0, weight: 0 };
      const dr = b.r - a.r, dx = (b.cx - a.cx) / G.COLW;
      const w = 1 / (Math.abs(dr) + 0.3 * Math.abs(dx));
      p.x += w * Math.tanh(dx);
      p.y += w * Math.sign(dr);
      p.weight += w;
    }
    for (const e of edges) {
      const a = P.byId[e.from], b = P.byId[e.to];
      attract(a, b); attract(b, a);
    }
    for (const boxes of Object.values(layers)) {
      boxes.sort((a, b) => a.x - b.x);
      centerMath(P, boxes);
      boxes.sort((a, b) => a.x - b.x);
      const centers = boxes.map(b => b.cx);
      boxes.forEach((b, i) => {
        if (b.ids || !b.r || b.k === 'op') return;
        const p = pull[b.id];
        // Each neighbour can use half of the spare gap, never the routing space.
        const extra = j => Math.max(0, (Math.abs(centers[j] - centers[i]) - (boxes[j].w + b.w) / 2 - 58) / 2);
        const left = i ? extra(i - 1) : b.x - G.SIDE - 48;
        const right = i + 1 < boxes.length ? extra(i + 1) : P.W - b.x - b.w - G.SIDE - 48;
        const dx = p ? 120 * p.x / (0.7 + p.weight) : 0;
        b.x += Math.round(Math.max(-left, Math.min(right, dx)));
        b.cx = b.x + b.w / 2;
        const dy = p ? 25 * p.y / (0.5 + p.weight) : 0;
        // A shallow wave breaks ties between nodes with the same pull. Bound
        // the offset to keep even the closest adjacent rows clear of arrows.
        const wave = Math.sin(b.cx / 157 + b.r * 1.4) + 0.6 * Math.cos(b.cx / 97 + 4.1 * b.r);
        const offset = Math.tanh((dy + 27 * wave) / 25);
        const open = Math.abs(rowTop(b.r + Math.sign(offset)) - rowTop(b.r));
        b.y += Math.round(offset * Math.min(70, (open - G.NODEH - 44) / 2));
        b.cy = b.y + b.h / 2;
      });
    }
    for (const row of Object.values(P.rows)) row.sort((a, b) => a.x - b.x);
    return layers;
  }

  // Spread a fan in the order in which the paths leave the row. The ends of
  // the fan stay inside the node, clear of the status and task badges.
  function ports(groups, P, outgoing) {
    const next = e => e.points.at(outgoing ? 1 : -2).x;
    for (const [id, edges] of Object.entries(groups)) {
      const b = P.byId[id], mid = (edges.length - 1) / 2;
      if (b.side != null) continue;
      const step = Math.min(b.k === 'logic' ? 110 : outgoing ? 22 : 26, (b.w - 54) / Math.max(1, 2 * mid));
      edges.sort((a, b) => next(a) - next(b));
      edges.forEach((e, i) => {
        const x = b.cx + (step < 1 ? (i - mid) * step : Math.round((i - mid) * step));
        e.points.at(outgoing ? 0 : -1).x = x;
        if (outgoing) e.sx = x;
        else {
          e.tx = x;
          e.headWidth = Math.min(10, step * 0.88);
        }
      });
    }
  }

  // Each long link gets its own passage through each intervening row.
  // Ordered minimum-cost matching spreads parallel links without changing
  // their left-to-right order or sending them around the outside of the map.
  function passages(blocks, width, count) {
    const gaps = [];
    let left = G.SIDE + G.PAD;
    for (const o of [...blocks, { x: width - G.SIDE, w: 0 }]) {
      const right = o.x - G.PAD;
      if (right > left) gaps.push([left, right]);
      left = Math.max(left, o.x + o.w + G.PAD);
    }
    const room = gaps.reduce((sum, [a, b]) => sum + b - a, 0);
    if (!room) throw new Error('No room for links through this row');
    // Give the matcher several choices per link. Filling every slot sent
    // the dense fan from L1–L3 out to both margins on its way down.
    const step = Math.min(12, room / (3 * count));
    const slots = [];
    for (const [a, b] of gaps) {
      const n = Math.floor((b - a) / step);
      for (let i = 0; i <= n; i++) slots.push((a + b) / 2 + (i - n / 2) * step);
    }
    return slots;
  }

  function match(points, slots) {
    const n = points.length, m = slots.length;
    for (const p of points) p.aim = (p.before.x + p.after.x) / 2;
    points.sort((a, b) => a.aim - b.aim);
    // cost[j] is the cheapest assignment using the first j slots. Keep the
    // decisions so we can recover all the chosen slots in reverse order.
    const cost = new Float64Array(m + 1), take = new Uint8Array(n * m);
    for (let i = 0; i < n; i++) {
      let prev = cost[i];
      cost[i] = Infinity;
      for (let j = i; j <= m - n + i; j++) {
        const assign = prev + (slots[j] - points[i].aim) ** 2;
        prev = cost[j + 1];
        if (assign < cost[j]) {
          cost[j + 1] = assign;
          take[i * m + j] = 1;
        } else cost[j + 1] = cost[j];
      }
    }
    for (let i = n - 1, j = m - 1; i >= 0; j--) {
      if (j < i) throw new Error('Cannot place all links in row ' + points[i].r);
      if (take[i * m + j]) points[i--].x = slots[j];
    }
  }

  function routeRows(P, layers, edges, inc, out, saved, record) {
    const rows = [];
    for (const e of edges) {
      const a = P.byId[e.from], b = P.byId[e.to];
      e.points = [{ x: a.cx, y: a.y + a.h, r: a.r, id: a.id }];
      for (let r = a.r + 1; r < b.r; r++) {
        const p = { r, x: a.cx + (b.cx - a.cx) * (r - a.r) / (b.r - a.r), y: rowTop(r) + G.NODEH / 2 };
        (rows[r] ||= []).push(p);
        e.points.push(p);
      }
      e.points.push({ x: b.cx, y: b.y - 16, r: b.r, id: b.id });
      for (let i = 1; i < e.points.length - 1; i++) {
        e.points[i].before = e.points[i - 1];
        e.points[i].after = e.points[i + 1];
      }
    }
    const slots = rows.map((ps, r) => passages(layers[r] || [], P.W, ps.length));
    // The solver assigns a slot to every bend. Save the slot numbers, not
    // thousands of repeated SVG curves. Both paths use the same drawing code.
    if (saved) {
      let j = 0;
      for (const e of edges) {
        e.sx = e.points[0].x = saved[j++];
        e.tx = e.points.at(-1).x = saved[j++];
        e.headWidth = saved[j++];
        for (let i = 1; i < e.points.length - 1; i++) {
          const p = e.points[i];
          p.x = slots[p.r][saved[j++]];
        }
      }
      return;
    }
    // Sweep from both ends so the position of a bend reflects both endpoints.
    for (let pass = 0; pass < 6; pass++) {
      for (let i = 0; i < rows.length; i++) {
        const r = pass % 2 ? rows.length - i - 1 : i;
        if (rows[r]) match(rows[r], slots[r]);
      }
      ports(inc, P, false);
      ports(out, P, true);
    }
    if (record) {
      const indexes = slots.map(row => new Map(row.map((x, i) => [x, i])));
      record.rows = edges.flatMap(e => [e.sx, e.tx, e.headWidth,
        ...e.points.slice(1, -1).map(p => indexes[p.r].get(p.x))]);
    }
  }

  // Before moving sideways past a neighbouring box, clear its bottom
  // (or top, working back from the arrow). Otherwise draw a free curve.
  function shoulder(a, b, row, sign) {
    const dx = b.x - a.x, dir = Math.sign(dx);
    let y = a.y, run = Math.abs(dx);
    for (const o of row || []) {
      if (o.id === a.id || o.x - G.PAD >= Math.max(a.x, b.x) ||
          o.x + o.w + G.PAD <= Math.min(a.x, b.x)) continue;
      const end = sign > 0 ? o.y + o.h + 14 : o.y - 14;
      if (sign * (end - a.y) <= 0) continue;
      y = sign > 0 ? Math.max(y, end) : Math.min(y, end);
      run = Math.min(run, (dir > 0 ? o.x - a.x : a.x - o.x - o.w) - G.PAD);
    }
    if (y === a.y) return null;
    const move = Math.abs(dx) * (y - a.y) / (b.y - a.y);
    return [a.x + dir * Math.max(0, Math.min(run * 0.81, move)), y];
  }

  // The harmonic mean follows both adjacent slopes without overshooting.
  function tangent(a, b) {
    return a * b > 0 ? 2 * a * b / (a + b) : 0;
  }

  // Monotone cubic interpolation. Each segment and both of its control
  // points stay in the empty rectangle between consecutive waypoints.
  function route(e, layers) {
    const round = v => Math.round(v * 100) / 100;
    const pts = [[e.sx, e.points[0].y]];
    for (let i = 1; i < e.points.length; i++) {
      const a = e.points[i - 1], b = e.points[i];
      const exit = shoulder(a, b, layers[a.r], 1);
      const entry = shoulder(b, a, layers[b.r], -1);
      if (exit) pts.push(exit.map(round));
      if (entry) pts.push(entry.map(round));
      pts.push([round(b.x), b.y]);
    }
    // End in a short vertical stem so wide curves enter the arrow cleanly.
    const tip = pts.at(-1)[1] + 16;
    pts.push([e.tx, tip - 6]);
    delete e.points;
    const slopes = pts.slice(1).map(([x, y], i) => (x - pts[i][0]) / (y - pts[i][1]));
    const slope = i => tangent(slopes[i - 1], slopes[i]);
    let d = 'M' + pts[0];
    for (let i = 1; i < pts.length; i++) {
      const [x, y] = pts[i - 1], [u, v] = pts[i];
      const h = (v - y) / (Math.abs(u - x) > 2 * (v - y) ? 2 : 3);
      d += 'C' + [x + h * slope(i - 1), y + h, u - h * slope(i), v - h, u, v].map(round);
    }
    finish(e, d, pts, tip);
  }

  function finish(e, d, pts, tip) {
    e.pts = [...pts, [e.tx, tip]];
    e.d = d;
    const half = e.headWidth / 2;
    e.head = [[e.tx, tip], [e.tx - half, tip - 10], [e.tx + half, tip - 10]].join(' ');
  }

  const ease = t => t * t * (3 - 2 * t);

  // Measure x from the source column toward the result on either side.
  // Aim between a straight line and a gentle S when choosing a passage.
  function sidePassages(e, blocks, dir, end) {
    const guide = x => e.sy + (e.ty - e.sy) * (x / end + ease(x / end)) / 2;
    const obstacles = [];
    for (const b of blocks) {
      const x = dir * (b.cx - e.sx), half = b.w / 2 + 16;
      if (x + half <= 0 || x - half >= end || b.id === e.to) continue;
      // Offset nearby paths around a common corner in their natural order.
      const bias = 4 * Math.tanh((guide(x) - b.y - b.h / 2) / b.h);
      obstacles.push({ l: Math.max(0, x - half), r: Math.min(end, x + half),
        top: b.y - 18 + bias, bottom: b.y + b.h + 18 + bias });
    }
    obstacles.sort((a, b) => b.r - a.r || a.l - b.l);
    // At either edge of each box, record the free interval nearest the
    // desired curve. Keep the same side of a box across its entire width.
    const xs = [...new Set([0, end, ...obstacles.flatMap(b => [b.l, b.r])])].sort((a, b) => a - b);
    const limits = xs.map(x => ({ x, lo: -Infinity, hi: Infinity }));
    // Sweep back from the destination. The far end of each obstacle
    // contains all constraints imposed by those already processed.
    let i = xs.length - 1;
    for (const b of obstacles) {
      while (xs[i] > b.r) i--;
      const { lo, hi } = limits[i];
      const y = b.r === end ? e.ty : guide((b.l + b.r) / 2);
      const above = Math.max(lo, Math.min(hi, y)) < (b.top + b.bottom) / 2;
      for (let j = i; j >= 0 && xs[j] >= b.l; j--) {
        const p = limits[j];
        if (above) p.hi = Math.min(p.hi, b.top);
        else p.lo = Math.max(p.lo, b.bottom);
      }
    }

    limits[0].y = e.sy;
    limits.at(-1).y = e.ty;
    return limits;
  }

  // Start with one smooth Bézier. Split it at the most obstructed point
  // until it clears each box. Monotonicity keeps the interior clear too.
  function sideCurve(e, blocks, saved, record) {
    const dir = Math.sign(e.tx - e.sx), end = Math.abs(e.tx - e.sx) - 14;
    const limits = saved ? saved.map(([x, y]) => ({ x, y })) : sidePassages(e, blocks, dir, end);
    const knots = saved ? limits.map((_, i) => i) : [0, limits.length - 1];
    const slope = (p, q) => (q.y - p.y) / (q.x - p.x);
    for (;;) {
      let worst = 0, insert, index, height;
      for (let j = 0; j < knots.length; j++) {
        const p = limits[knots[j]];
        const l = j ? slope(limits[knots[j - 1]], p) : 0;
        const r = j + 1 < knots.length ? slope(p, limits[knots[j + 1]]) : 0;
        p.m = tangent(l, r);
      }
      for (let j = 1; j < knots.length; j++) {
        const p = limits[knots[j - 1]], q = limits[knots[j]], w = q.x - p.x;
        for (let k = knots[j - 1] + 1; k < knots[j]; k++) {
          const c = limits[k], t = (c.x - p.x) / w;
          const y = p.y + (q.y - p.y) * ease(t) + w * t * (1 - t) * (p.m * (1 - t) - q.m * t);
          const h = Math.max(c.lo, Math.min(c.hi, y));
          if (Math.abs(y - h) > worst) {
            worst = Math.abs(y - h); insert = j; index = k; height = h;
          }
        }
      }
      if (!worst) break;
      limits[index].y = height;
      knots.splice(insert, 0, index);
    }
    if (record) record.sides.push(knots.map(i => [limits[i].x, limits[i].y]));
    const mapX = x => e.sx + dir * x;
    const pts = knots.map(k => [mapX(limits[k].x), limits[k].y]);
    let d = 'M' + pts[0];
    for (let j = 1; j < knots.length; j++) {
      const p = limits[knots[j - 1]], q = limits[knots[j]], h = (q.x - p.x) / 3;
      d += 'C' + [mapX(p.x + h), p.y + h * p.m, mapX(q.x - h), q.y - h * q.m,
        mapX(q.x), q.y].map(v => Math.round(v * 100) / 100);
    }
    const neck = e.tx - dir * 10, half = e.headWidth / 2;
    e.d = d + 'L' + [e.tx - dir * 6, e.ty];
    e.pts = [...pts, [e.tx, e.ty]];
    e.head = [[e.tx, e.ty], [neck, e.ty - half], [neck, e.ty + half]].join(' ');
  }

  function routeSides(P, layers, sides, saved, record) {
    // Order both fans by approach angle so that close neighbours don't
    // cross just as they leave a source or enter a result.
    for (const outgoing of [true, false]) {
      const fans = {};
      for (const e of sides) {
        const a = P.byId[e.from], b = P.byId[e.to];
        const box = outgoing ? a : b;
        const angle = (outgoing ? 1 : -1) * (b.cy - a.cy) / Math.abs(b.cx - a.cx);
        const side = outgoing ? a.side : 1 - a.side;
        (fans[box.id + ':' + side] ||= []).push({ e, box, side, angle });
      }
      for (const fan of Object.values(fans)) {
        const { box, side } = fan[0], mid = (fan.length - 1) / 2;
        const x = side ? box.x : box.x + box.w;
        const step = Math.min(14, (box.h - 34) / Math.max(1, 2 * mid));
        fan.sort((a, b) => a.angle - b.angle);
        fan.forEach(({ e }, i) => {
          const y = box.cy + (i - mid) * step;
          if (outgoing) { e.sx = x; e.sy = y; }
          else { e.tx = x; e.ty = y; e.headWidth = Math.min(10, step * 0.88); }
        });
      }
    }
    const blocks = saved ? null : Object.values(layers).flat();
    if (record) record.sides = [];
    sides.forEach((e, i) => sideCurve(e, blocks, saved?.[i], record));
  }

  // Only reuse a plan for the same ordered graph, box geometry and headings.
  // Editing a node or using a different data revision falls back to the solver.
  function routeKey(P, edges) {
    const input = JSON.stringify([G, P.W, Object.values(P.byId).map(b =>
      [b.id, b.r, b.x, b.y, b.w, b.h, b.side]), P.headings, edges.map(e => [e.from, e.to])]);
    let h = 2166136261;
    for (let i = 0; i < input.length; i++) h = Math.imul(h ^ input.charCodeAt(i), 16777619);
    return h >>> 0;
  }

  function compute(nodes, { routes = root.MAP_ROUTES, record } = {}) {
    const P = place(nodes), edges = parseEdges(nodes);
    P.headings = headings(P);
    const inc = {}, out = {}, vertical = [], sides = [], top = {};
    for (const e of edges) {
      (inc[e.to] ||= []).push(e);
      (out[e.from] ||= []).push(e);
      if (P.byId[e.from].side != null) sides.push(e);
      else {
        vertical.push(e);
        (top[e.to] ||= []).push(e);
      }
    }
    shortcuts(nodes, inc);
    orderInputs(P, inc, out);
    const layers = arrange(P, vertical);
    const key = (routes || record) && routeKey(P, edges);
    if (record) record.key = key;
    const plan = !record && routes?.key === key && routes?.sides?.length === sides.length ? routes : null;
    routeRows(P, layers, vertical, top, out, plan?.rows, record);
    vertical.forEach(e => route(e, layers));
    routeSides(P, layers, sides, plan?.sides, record);
    return { ...P, edges, G, rowTop };
  }

  /* The short name a box shows when the map is too far out for its label: one line, or two lines broken
     at a space, at a soft hyphen (U+00AD, shown as '-' at the break and dropped elsewhere) or after a
     hyphen in a name of one word. width(t) is the width of t at a 1px font. Two lines stand close, LH
     apart, and fill the height of the box. One line may run nearly the width of the box, but less in an
     open box, whose round ends and '?' badge come in further (W1OP); two lines keep clear of the corner
     badge and +N tag. The map draws every name at one shared size, so each name must fit at MIN map px
     or more for the labels to be readable in the initial view. */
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
