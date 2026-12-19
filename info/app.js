(() => {
'use strict';

/* ---------- helpers ---------- */
const $ = (id) => document.getElementById(id);
const root = document.documentElement;
const cssVar = (n) => getComputedStyle(root).getPropertyValue(n).trim();
const MINUS = '−';
const DEG = Math.PI / 180;
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const fmt = (v, n = 2) => {
  if (Math.abs(v) < 0.5 * Math.pow(10, -n)) v = 0;
  return v.toFixed(n).replace('-', MINUS);
};
const el = (tag, cls, text) => {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
};
/* scientific notation as HTML, built only from numbers */
const sciHTML = (v, unit = '', digits = 2) => {
  const u = unit ? ' ' + unit : '';
  if (v === 0) return '0' + u;
  let e = Math.floor(Math.log10(Math.abs(v)));
  let m = (v / Math.pow(10, e)).toFixed(digits - 1);
  if (Math.abs(parseFloat(m)) >= 10) { e += 1; m = (v / Math.pow(10, e)).toFixed(digits - 1); }
  if (e >= -2 && e <= 3) return String(Number(v.toPrecision(digits))).replace('-', MINUS) + u;
  return `${m.replace('-', MINUS)} × 10<sup>${String(e).replace('-', MINUS)}</sup>${u}`;
};
const pow10HTML = (k) => `10<sup>${String(k).replace('-', MINUS)}</sup>`;
const hexRGB = (h) => {
  h = h.replace('#', '');
  if (h.length === 3) h = h.split('').map((c) => c + c).join('');
  const n = parseInt(h, 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
};
const mixRGB = (a, b, t) => a.map((v, i) => Math.round(v + (b[i] - v) * t));
const lum = (c) => {
  const f = (v) => { v /= 255; return v <= 0.03928 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4); };
  return 0.2126 * f(c[0]) + 0.7152 * f(c[1]) + 0.0722 * f(c[2]);
};
const refreshers = [];   // redraw hooks for theme changes and resizes

/* ---------- 1. flip a bit ---------- */
function initFlip() {
  const s = $('flip-t'); if (!s) return;
  const btn = $('flip-play');
  let raf = 0;
  const upd = () => {
    const t = s.value / 100;
    $('flip-t-out').textContent = Math.round(t * 100) + '%';
    $('flip-c-dot').setAttribute('cy', (30 + 160 * t).toFixed(1));
    $('flip-c-p0').textContent = fmt(1 - t);
    $('flip-c-pur').textContent = fmt(Math.abs(1 - 2 * t));
    $('flip-c-msg').textContent = t < 0.005 ? 'Certainly 0.' : t > 0.995 ? 'Certainly 1.'
      : Math.abs(t - 0.5) < 0.006 ? 'A fair coin. The starting value is gone, and no reversible step can bring it back.'
      : 'A biased coin. Part of the starting value has been forgotten.';
    const a = Math.PI * t, x = (120 + 80 * Math.sin(a)).toFixed(1), y = (110 - 80 * Math.cos(a)).toFixed(1);
    $('flip-q-dot').setAttribute('cx', x); $('flip-q-dot').setAttribute('cy', y);
    $('flip-q-arm').setAttribute('x2', x); $('flip-q-arm').setAttribute('y2', y);
    $('flip-q-p0').textContent = fmt((1 + Math.cos(a)) / 2);
    $('flip-q-pur').textContent = fmt(1);
    $('flip-q-msg').textContent = t < 0.005 ? 'Certainly 0.' : t > 0.995 ? 'Certainly 1.'
      : 'Still a pure state. A measurement along the arrow has a certain outcome.';
  };
  const stop = () => { if (raf) cancelAnimationFrame(raf); raf = 0; btn.textContent = 'Play the flip'; };
  s.addEventListener('input', () => { stop(); upd(); });
  btn.addEventListener('click', () => {
    if (raf) { stop(); return; }
    const t0 = performance.now();
    btn.textContent = 'Stop';
    const tick = (now) => {
      const u = Math.min(1, (now - t0) / 3600);
      s.value = Math.round(u * 100); upd();
      if (u < 1) raf = requestAnimationFrame(tick); else stop();
    };
    raf = requestAnimationFrame(tick);
  });
  upd();
}

/* ---------- 2. which dimensions survive ---------- */
function initDim() {
  const s = $('dim-d'); if (!s) return;
  const SUP = { 2: '²', 3: '³', 4: '⁴' };
  const upd = () => {
    const d = +s.value, K2 = d + 1, r = Math.log2(K2), ri = Math.round(r);
    const whole = (K2 & (K2 - 1)) === 0;
    $('dim-d-out').textContent = 'd = ' + d;
    $('dim-shape').textContent = d === 1 ? 'a line segment' : d === 2 ? 'a disk' : d === 3 ? 'a solid ball' : 'a ball in ' + d + ' dimensions';
    $('dim-k2').textContent = String(K2);
    $('dim-r').textContent = whole ? String(ri) : r.toFixed(3);
    $('dim-k3').textContent = whole ? String(Math.pow(3, ri)) : Math.pow(3, r).toFixed(2);
    $('dim-k5').textContent = whole ? String(Math.pow(5, ri)) : Math.pow(5, r).toFixed(2);
    let msg;
    if (!whole) {
      msg = `A three-level system would need ${Math.pow(3, r).toFixed(2)} numbers, and a count cannot be a fraction.`;
      if (d === 2) msg += ' This disk is the bit of quantum theory written with real numbers only.';
      if (d === 5) msg += ' This is the bit of quantum theory written with quaternions.';
    } else if (d === 1) msg = 'K = N. The classical segment fails A13 if both ends belong to the same sector.';
    else if (d === 3) msg = 'K = N². The qubit fits both the count and the pair model below.';
    else msg = `K = N${SUP[ri] || '^' + ri}. The count allows it. The pair model below rules it out.`;
    const v = $('dim-verdict');
    v.replaceChildren(el('span', 'tag ' + (whole ? 'ok' : 'no'), whole ? 'Passes the count' : 'Fails the count'), document.createTextNode(msg));
  };
  s.addEventListener('input', upd);
  upd();
}

/* ---------- 3. who passes local tomography ---------- */
function initTheories() {
  const a = $('th-na'), b = $('th-nb'), body = $('th-body'); if (!a || !body) return;
  const T = [
    { name: 'Classical probability', f: 'N', K: (N) => N },
    { name: 'Quantum theory with real numbers', f: 'N(N + 1)/2', K: (N) => N * (N + 1) / 2 },
    { name: 'Quantum theory with complex numbers', f: 'N²', K: (N) => N * N },
    { name: 'Quantum theory with quaternions', f: 'N(2N − 1)', K: (N) => N * (2 * N - 1) },
  ];
  const upd = () => {
    const na = +a.value, nb = +b.value;
    $('th-na-out').textContent = na + ' levels';
    $('th-nb-out').textContent = nb + ' levels';
    body.replaceChildren();
    for (const t of T) {
      const ka = t.K(na), kb = t.K(nb), prod = ka * kb, pair = t.K(na * nb), diff = pair - prod;
      const tr = el('tr');
      tr.append(el('td', '', t.name), el('td', 'num opt', t.f), el('td', 'num opt', String(ka)), el('td', 'num opt', String(kb)), el('td', 'num', String(prod)), el('td', 'num', String(pair)));
      const td = el('td');
      const tag = el('span', 'status ' + (diff === 0 ? 'shown' : 'open'), diff === 0 ? 'Passes' : 'Fails');
      const why = diff === 0 ? ' The two counts match.' : diff > 0 ? ` ${diff} number${diff === 1 ? '' : 's'} out of local reach.` : ` Local tables over-count by ${-diff}.`;
      td.append(tag, document.createTextNode(why));
      tr.append(td);
      body.append(tr);
    }
  };
  a.addEventListener('input', upd); b.addEventListener('input', upd);
  upd();
}

/* ---------- 4. the Bloch ball ---------- */
function initBloch() {
  const cv = $('bloch'); if (!cv) return;
  const ctx = cv.getContext('2d');
  const sl = { th: $('b-th'), ph: $('b-ph'), r: $('b-r'), mth: $('b-mth'), mph: $('b-mph') };
  const AX = { x: [1, 0, 0], y: [0, 1, 0], z: [0, 0, 1] };
  const B = { v: [0, 0, 1], az: 0.5, el: 0.3, axis: 'y', playing: false, last: 0, shots: null, raf: 0 };
  const sph = (th, ph, r = 1) => [r * Math.sin(th) * Math.cos(ph), r * Math.sin(th) * Math.sin(ph), r * Math.cos(th)];
  const nvec = () => sph(sl.mth.value * DEG, sl.mph.value * DEG);
  const fromSliders = () => { B.v = sph(sl.th.value * DEG, sl.ph.value * DEG, sl.r.value / 100); };
  const syncSliders = () => {
    const [x, y, z] = B.v, r = Math.hypot(x, y, z);
    if (r < 1e-6) return;
    sl.th.value = Math.round(Math.acos(clamp(z / r, -1, 1)) / DEG);
    let p = Math.atan2(y, x) / DEG; if (p < 0) p += 360;
    sl.ph.value = Math.round(p);
  };
  const cfmt = (re, im) => {
    const zero = (v) => Math.abs(v) < 0.005;
    if (zero(im)) return fmt(re);
    if (zero(re)) return fmt(im) + 'i';
    return `${fmt(re)} ${im < 0 ? MINUS : '+'} ${fmt(Math.abs(im))}i`;
  };

  function draw() {
    const dpr = window.devicePixelRatio || 1, w = cv.clientWidth, h = cv.clientHeight;
    if (!w || !h) return;
    const pw = Math.round(w * dpr), ph = Math.round(h * dpr);
    if (cv.width !== pw || cv.height !== ph) { cv.width = pw; cv.height = ph; }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);
    const ink = cssVar('--ink'), muted = cssVar('--muted'), q = cssVar('--q'), wash = cssVar('--q-wash'), surf = cssVar('--surface');
    const R = Math.min(w, h) / 2 - 36, cx = w / 2, cy = h / 2;
    const ca = Math.cos(B.az), sa = Math.sin(B.az), ce = Math.cos(B.el), se = Math.sin(B.el);
    const C = [ce * ca, ce * sa, se], ER = [-sa, ca, 0], EU = [-se * ca, -se * sa, ce];
    const P = (p) => ({ x: cx + R * dot(p, ER), y: cy - R * dot(p, EU), d: dot(p, C) });
    const scale = (p, k) => [p[0] * k, p[1] * k, p[2] * k];

    // body
    ctx.beginPath(); ctx.arc(cx, cy, R, 0, 2 * Math.PI);
    ctx.fillStyle = wash; ctx.fill();
    ctx.lineWidth = 1.25; ctx.strokeStyle = muted; ctx.globalAlpha = 0.8; ctx.stroke(); ctx.globalAlpha = 1;

    // three great circles, back halves faint
    const rings = [(t) => [Math.cos(t), Math.sin(t), 0], (t) => [Math.cos(t), 0, Math.sin(t)], (t) => [0, Math.cos(t), Math.sin(t)]];
    const M = 96;
    for (const front of [false, true]) {
      ctx.beginPath();
      for (const f of rings) for (let i = 0; i < M; i++) {
        const a = P(f(2 * Math.PI * i / M)), b = P(f(2 * Math.PI * (i + 1) / M));
        if ((a.d + b.d >= 0) === front) { ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); }
      }
      ctx.strokeStyle = muted; ctx.lineWidth = 1; ctx.globalAlpha = front ? 0.5 : 0.18; ctx.stroke();
    }
    ctx.globalAlpha = 1;

    // coordinate axes and labels
    ctx.strokeStyle = muted; ctx.lineWidth = 1; ctx.globalAlpha = 0.45; ctx.beginPath();
    for (const k of ['x', 'y', 'z']) { const a = P(scale(AX[k], -1)), b = P(AX[k]); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); }
    ctx.stroke(); ctx.globalAlpha = 1;
    ctx.font = '500 13px "IBM Plex Mono", ui-monospace, Menlo, monospace';
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillStyle = ink;
    const labels = [[[0, 0, 1.17], '|0⟩'], [[0, 0, -1.17], '|1⟩'], [[1.24, 0, 0], 'x'], [[0, 1.24, 0], 'y']];
    for (const [p, t] of labels) { const s = P(p); ctx.fillText(t, s.x, s.y); }

    // measurement direction: dashed line, filled dot at the yes end
    const n = nvec(), np = P(n), nm = P(scale(n, -1));
    ctx.setLineDash([5, 4]); ctx.strokeStyle = ink; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.moveTo(nm.x, nm.y); ctx.lineTo(np.x, np.y); ctx.stroke(); ctx.setLineDash([]);
    ctx.beginPath(); ctx.arc(nm.x, nm.y, 4.5, 0, 2 * Math.PI); ctx.fillStyle = surf; ctx.fill(); ctx.strokeStyle = ink; ctx.lineWidth = 1.5; ctx.stroke();
    ctx.beginPath(); ctx.arc(np.x, np.y, 5.5, 0, 2 * Math.PI); ctx.fillStyle = ink; ctx.fill(); ctx.strokeStyle = surf; ctx.lineWidth = 2; ctx.stroke();

    // shadow of the state on the measurement direction
    const tipP = P(B.v), sh = P(scale(n, dot(n, B.v)));
    ctx.strokeStyle = muted; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(tipP.x, tipP.y); ctx.lineTo(sh.x, sh.y); ctx.stroke();
    ctx.beginPath(); ctx.arc(sh.x, sh.y, 4.5, 0, 2 * Math.PI); ctx.fillStyle = q; ctx.fill(); ctx.strokeStyle = surf; ctx.lineWidth = 2; ctx.stroke();

    // the state
    ctx.strokeStyle = q; ctx.lineWidth = 3; ctx.lineCap = 'round';
    ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(tipP.x, tipP.y); ctx.stroke(); ctx.lineCap = 'butt';
    ctx.beginPath(); ctx.arc(tipP.x, tipP.y, 6.5, 0, 2 * Math.PI); ctx.fillStyle = q; ctx.fill(); ctx.strokeStyle = surf; ctx.lineWidth = 2; ctx.stroke();
  }

  function update() {
    const [x, y, z] = B.v, r = Math.hypot(x, y, z), n = nvec();
    const p = clamp((1 + dot(n, B.v)) / 2, 0, 1);
    document.querySelectorAll('[data-north]').forEach(b => {
      const matches = n[2] > 0.99999 && Math.abs(z - r) < 1e-6 && Math.abs(100 * r - Number(b.dataset.north)) < 1e-6;
      b.setAttribute('aria-pressed', String(matches));
    });
    $('b-th-out').textContent = sl.th.value + '°';
    $('b-ph-out').textContent = sl.ph.value + '°';
    $('b-r-out').textContent = fmt(r);
    $('b-mth-out').textContent = sl.mth.value + '°';
    $('b-mph-out').textContent = sl.mph.value + '°';
    $('b-vec').textContent = `r = (${fmt(x)}, ${fmt(y)}, ${fmt(z)})`;
    $('r00').textContent = fmt((1 + z) / 2); $('r01').textContent = cfmt(x / 2, -y / 2);
    $('r10').textContent = cfmt(x / 2, y / 2); $('r11').textContent = fmt((1 - z) / 2);
    if (r > 0.995) {
      const th = Math.acos(clamp(z / r, -1, 1)), ph = Math.atan2(y, x);
      const a1 = cfmt(Math.sin(th / 2) * Math.cos(ph), Math.sin(th / 2) * Math.sin(ph));
      $('b-psi').textContent = `|ψ⟩ = ${fmt(Math.cos(th / 2))} |0⟩ + (${a1}) |1⟩`;
    } else {
      $('b-psi').textContent = 'A mixed state has no single |ψ⟩. The matrix ρ is its full description.';
    }
    $('b-pred').style.width = (p * 100).toFixed(1) + '%';
    $('b-pred-out').textContent = (p * 100).toFixed(1) + '%';
    if (B.shots) {
      const f = B.shots.yes / B.shots.n;
      $('b-obs').style.width = (f * 100).toFixed(1) + '%';
      $('b-obs-out').textContent = (f * 100).toFixed(1) + '%';
      $('b-obs-msg').textContent = `${B.shots.yes} said yes and ${B.shots.n - B.shots.yes} said no. Each copy gives one answer, and only the tally approaches the prediction.`;
    } else {
      $('b-obs').style.width = '0%';
      $('b-obs-out').textContent = '–';
      $('b-obs-msg').textContent = 'Not measured yet.';
    }
    document.querySelectorAll('[data-maxis]').forEach((b) => b.setAttribute('aria-pressed', String(dot(n, AX[b.dataset.maxis]) > 0.9995)));
    document.querySelectorAll('[data-haxis]').forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.haxis === B.axis)));
    draw();
  }

  const rot = (v, k, a) => {
    const c = Math.cos(a), s = Math.sin(a), kv = dot(k, v), kxv = cross(k, v);
    return [0, 1, 2].map((i) => v[i] * c + kxv[i] * s + k[i] * kv * (1 - c));
  };
  const step = (ts) => {
    if (!B.playing) return;
    const dt = B.last ? Math.min(0.05, (ts - B.last) / 1000) : 0;
    B.last = ts;
    B.v = rot(B.v, AX[B.axis], 0.9 * dt);
    B.shots = null;
    syncSliders(); update();
    B.raf = requestAnimationFrame(step);
  };
  const setPlaying = (on) => {
    B.playing = on; B.last = 0;
    const btn = $('b-play');
    btn.textContent = on ? 'Pause' : 'Play';
    btn.setAttribute('aria-pressed', String(on));
    if (on) B.raf = requestAnimationFrame(step); else cancelAnimationFrame(B.raf);
  };

  for (const k of ['th', 'ph', 'r']) sl[k].addEventListener('input', () => { fromSliders(); B.shots = null; update(); });
  for (const k of ['mth', 'mph']) sl[k].addEventListener('input', () => { B.shots = null; update(); });
  document.querySelectorAll('[data-maxis]').forEach((b) => b.addEventListener('click', () => {
    const a = b.dataset.maxis;
    sl.mth.value = a === 'z' ? 0 : 90; sl.mph.value = a === 'y' ? 90 : 0;
    B.shots = null; update();
  }));
  document.querySelectorAll('[data-haxis]').forEach((b) => b.addEventListener('click', () => { B.axis = b.dataset.haxis; update(); }));
  document.querySelectorAll('[data-north]').forEach(b => b.addEventListener('click', () => {
    setPlaying(false);
    sl.th.value = sl.ph.value = sl.mth.value = sl.mph.value = 0;
    sl.r.value = b.dataset.north;
    B.shots = null; fromSliders(); update();
  }));
  $('b-play').addEventListener('click', () => setPlaying(!B.playing));
  $('b-measure').addEventListener('click', () => {
    const p = clamp((1 + dot(nvec(), B.v)) / 2, 0, 1);
    let yes = 0;
    for (let i = 0; i < 200; i++) if (Math.random() < p) yes++;
    B.shots = { yes, n: 200 };
    update();
  });

  // turn the view by dragging or with arrow keys
  let drag = null;
  cv.addEventListener('pointerdown', (e) => { drag = { x: e.clientX, y: e.clientY }; try { cv.setPointerCapture(e.pointerId); } catch (_) { /* ignore */ } });
  cv.addEventListener('pointermove', (e) => {
    if (!drag) return;
    B.az -= (e.clientX - drag.x) * 0.01;
    B.el = clamp(B.el + (e.clientY - drag.y) * 0.01, -1.45, 1.45);
    drag = { x: e.clientX, y: e.clientY };
    draw();
  });
  const endDrag = () => { drag = null; };
  cv.addEventListener('pointerup', endDrag); cv.addEventListener('pointercancel', endDrag);
  cv.addEventListener('keydown', (e) => {
    const k = { ArrowLeft: [0.12, 0], ArrowRight: [-0.12, 0], ArrowUp: [0, 0.12], ArrowDown: [0, -0.12] }[e.key];
    if (!k) return;
    e.preventDefault();
    B.az += k[0]; B.el = clamp(B.el + k[1], -1.45, 1.45);
    draw();
  });

  fromSliders();
  update();
  refreshers.push(draw);
  if (window.ResizeObserver) new ResizeObserver(draw).observe(cv);
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(draw);
}

/* ---------- 5. two bits ---------- */
function initPair() {
  const s = $('p-a'), heat = $('heat'); if (!s || !heat) return;
  const L = ['I', 'X', 'Y', 'Z'];
  const AXN = { X: 'x', Y: 'y', Z: 'z' };
  const st = { mode: 'pure', M: null };
  const cells = [];
  const tipDefault = 'Point at a cell, or tab to it, to see what it measures.';
  const describe = (i, j, v) => {
    const val = fmt(v);
    if (i === 0 && j === 0) return 'Always 1. Probabilities add up to one, so this cell carries no information.';
    if (j === 0) return `${val}. Alice measures along ${AXN[L[i]]} and Bob does nothing. This is the ${AXN[L[i]]} coordinate of Alice's own point in the ball.`;
    if (i === 0) return `${val}. Bob measures along ${AXN[L[j]]} and Alice does nothing. This is the ${AXN[L[j]]} coordinate of Bob's own point in the ball.`;
    return `${val}. Alice measures along ${AXN[L[i]]}, Bob measures along ${AXN[L[j]]}, and they average the product of their results, each counted as +1 or ${MINUS}1.`;
  };
  // header row, then one row per Alice setting
  heat.append(el('span', 'h', ''));
  for (let j = 0; j < 4; j++) heat.append(el('span', 'h' + (j === 0 ? ' col0' : ''), L[j]));
  for (let i = 0; i < 4; i++) {
    heat.append(el('span', 'h' + (i === 0 ? ' row0' : ''), L[i]));
    for (let j = 0; j < 4; j++) {
      const c = el('span', 'cell' + (i === 0 ? ' row0' : '') + (j === 0 ? ' col0' : ''));
      c.tabIndex = 0;
      const show = () => { $('heat-tip').textContent = `Alice ${L[i]}, Bob ${L[j]}: ` + describe(i, j, st.M[i][j]); };
      c.addEventListener('pointerenter', show);
      c.addEventListener('focus', show);
      c.addEventListener('pointerleave', () => { $('heat-tip').textContent = tipDefault; });
      c.addEventListener('blur', () => { $('heat-tip').textContent = tipDefault; });
      heat.append(c);
      cells.push({ c, i, j });
    }
  }
  $('heat-tip').textContent = tipDefault;

  const paint = () => {
    const mid = hexRGB(cssVar('--mid')), q = hexRGB(cssVar('--q')), co = hexRGB(cssVar('--c'));
    for (const { c, i, j } of cells) {
      const v = st.M[i][j];
      const fixed = i === 0 && j === 0;
      const fill = fixed ? mid : mixRGB(mid, v >= 0 ? q : co, Math.min(1, Math.abs(v)));
      const Lf = lum(fill);
      c.style.background = `rgb(${fill.join(',')})`;
      c.style.color = (1.05 / (Lf + 0.05)) > ((Lf + 0.05) / 0.0533) ? '#ffffff' : '#0b0b0b';
      c.textContent = fixed ? '1' : fmt(v);
      c.setAttribute('aria-label', `Alice ${L[i]}, Bob ${L[j]}: ${fmt(v)}`);
    }
  };

  const upd = () => {
    const deg = +s.value, a = deg * DEG, mix = st.mode !== 'pure', independent = st.mode === 'independent';
    const az = mix ? 0 : Math.cos(2 * a);
    const T = mix ? [0, 0, independent ? 0 : 1] : [Math.sin(2 * a), -Math.sin(2 * a), 1];
    st.M = [[1, 0, 0, az], [0, T[0], 0, 0], [0, 0, T[1], 0], [az, 0, 0, T[2]]];
    // Average (1 + a)(1 + b)/4, with the two z averages and their correlation.
    const both = (1 + st.M[3][0] + st.M[0][3] + st.M[3][3]) / 4;
    $('p-odds').textContent = (100 * both).toFixed(1) + '%';
    $('p-a-out').textContent = mix ? '–' : deg + '°';
    s.disabled = mix;
    $('p-state').textContent = independent
      ? 'Each of 00, 01, 10 and 11 occurs one quarter of the time.'
      : mix
      ? 'Half the time 00, half the time 11. No superposition involved.'
      : `|ψ⟩ = ${fmt(Math.cos(a))} |00⟩ + ${fmt(Math.sin(a))} |11⟩`;
    const pur = Math.abs(az);
    $('p-pur').textContent = fmt(pur);
    $('p-pur-msg').textContent = mix
      ? 'Alice holds a fair coin, and the pair as a whole is mixed too. Nothing here needs quantum theory.'
      : pur > 0.995 ? 'Alice holds a pure state of her own. The pair is just two separate bits.'
      : pur < 0.005 ? 'Alice holds a fair coin, yet the pair as a whole is in a pure state. Everything known about the pair is in the correlations.'
      : 'Alice’s bit looks partly mixed, although the pair as a whole is pure.';
    const S = 2 * Math.sqrt(T[2] * T[2] + Math.max(T[0] * T[0], T[1] * T[1]));
    $('chsh-fill').style.width = (S / (2 * Math.SQRT2) * 100).toFixed(2) + '%';
    $('chsh-out').textContent = 'S = ' + fmt(S);
    $('chsh-msg').textContent = independent
      ? 'All nine correlations vanish. Independent fair coins give a score of zero.'
      : S > 2.005
      ? 'Above 2. No set of answers fixed in advance can produce these correlations.'
      : 'Exactly 2. Answers fixed in advance can account for everything this state does.';
    document.querySelectorAll('[data-pair]').forEach((b) => {
      const k = b.dataset.pair;
      b.setAttribute('aria-pressed', String(mix ? k === st.mode : +k === deg));
    });
    paint();
  };
  s.addEventListener('input', () => { st.mode = 'pure'; upd(); });
  document.querySelectorAll('[data-pair]').forEach((b) => b.addEventListener('click', () => {
    const k = b.dataset.pair;
    if (k === 'mix' || k === 'independent') st.mode = k; else { st.mode = 'pure'; s.value = k; }
    upd();
  }));
  upd();
  refreshers.push(paint);
}

/* ---------- 6. two lengths for every mass ---------- */
function initScale() {
  const wrap = $('scale-chart'); if (!wrap) return;
  const svg = $('scale-svg'), tip = $('scale-tip'), s = $('scale-m');
  const HBAR = 1.054571817e-34, CL = 2.99792458e8, GN = 6.6743e-11;
  const lgC = Math.log10(HBAR / CL), lgS = Math.log10(2 * GN / (CL * CL));
  const lgLP = Math.log10(Math.sqrt(HBAR * GN / Math.pow(CL, 3)));
  const xCross = (lgC - lgS) / 2;
  const X0 = -32, X1 = 32, Y0 = -76, Y1 = 18;
  const NS = 'http://www.w3.org/2000/svg';
  const S = (tag, attrs = {}, text) => {
    const e = document.createElementNS(NS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    if (text != null) e.textContent = text;
    return e;
  };
  const powText = (x, y, n, anchor) => {
    const t = S('text', { x, y, 'text-anchor': anchor });
    if (n === 0) { t.textContent = '1'; return t; }
    t.append('10', S('tspan', { dy: -5, 'font-size': 9 }, String(n).replace('-', MINUS)));
    return t;
  };
  let geo = null, cur = null, hover = null;

  function render() {
    const W = Math.max(280, Math.round(wrap.clientWidth || 600)), narrow = W < 520, H = narrow ? 300 : 360;
    const m = { l: 46, r: 12, t: 22, b: 40 };
    const pw = W - m.l - m.r, ph = H - m.t - m.b;
    const X = (v) => m.l + (v - X0) / (X1 - X0) * pw;
    const Y = (v) => m.t + (Y1 - v) / (Y1 - Y0) * ph;
    geo = { W, H, m, pw, ph, X, Y };
    svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
    svg.replaceChildren();

    for (const v of [-60, -40, -20, 0]) {
      svg.append(S('line', { class: 'gridl', x1: m.l, x2: W - m.r, y1: Y(v), y2: Y(v) }), powText(m.l - 7, Y(v) + 4, v, 'end'));
    }
    for (const v of (narrow ? [-20, 0, 20] : [-30, -20, -10, 0, 10, 20, 30])) {
      svg.append(S('line', { class: 'gridl', x1: X(v), x2: X(v), y1: m.t, y2: H - m.b }), powText(X(v), H - m.b + 17, v, 'middle'));
    }
    svg.append(S('line', { class: 'axisl', x1: m.l, x2: W - m.r, y1: H - m.b, y2: H - m.b }));
    svg.append(S('text', { x: W - m.r, y: H - 5, 'text-anchor': 'end' }, 'mass, kilograms'));
    svg.append(S('text', { x: 2, y: 12 }, 'length, meters'));

    // reference: the Planck length
    const yl = Y(lgLP);
    svg.append(S('line', { class: 'refl', x1: m.l, x2: W - m.r, y1: yl, y2: yl }));
    const rl = S('text', { x: W - m.r - 4, y: yl - 7, 'text-anchor': 'end' });
    if (narrow) rl.textContent = 'Planck length';
    else rl.append('Planck length, 1.6 × 10', S('tspan', { dy: -5, 'font-size': 9 }, MINUS + '35'), S('tspan', { dy: 5 }, ' m'));
    svg.append(rl);

    // the two series
    svg.append(S('line', { class: 'ser sq', x1: X(X0), y1: Y(lgC - X0), x2: X(X1), y2: Y(lgC - X1) }));
    svg.append(S('line', { class: 'ser sc', x1: X(X0), y1: Y(lgS + X0), x2: X(X1), y2: Y(lgS + X1) }));

    // direct labels at the well-separated upper ends
    const bx = X(X0) + 10, by = Y(lgC - X0) - 10;
    svg.append(S('line', { class: 'ser sq', x1: bx, x2: bx + 16, y1: by - 4, y2: by - 4 }), S('text', { class: 'lab', x: bx + 22, y: by }, 'quantum blur'));
    const hx = X(X1) - 4, hy = Y(lgS + X1) - 10;
    svg.append(S('line', { class: 'ser sc', x1: hx - 16, x2: hx, y1: hy - 4, y2: hy - 4 }), S('text', { class: 'lab', x: hx - 22, y: hy, 'text-anchor': 'end' }, 'horizon radius'));

    // crossing point
    svg.append(S('circle', { class: 'dot dk', cx: X(xCross), cy: Y(lgC - xCross), r: 4.5 }));

    cur = { line: S('line', { class: 'cur', y1: m.t, y2: H - m.b }), dq: S('circle', { class: 'dot dq', r: 5 }), dc: S('circle', { class: 'dot dc', r: 5 }) };
    svg.append(cur.line, cur.dq, cur.dc);
    place();
  }

  function place() {
    if (!geo || !cur) return;
    const x = hover != null ? hover : +s.value, px = geo.X(x);
    cur.line.setAttribute('x1', px); cur.line.setAttribute('x2', px);
    cur.dq.setAttribute('cx', px); cur.dq.setAttribute('cy', geo.Y(lgC - x));
    cur.dc.setAttribute('cx', px); cur.dc.setAttribute('cy', geo.Y(lgS + x));
    if (hover == null) { tip.hidden = true; return; }
    const row = (cls, html, name) => {
      const r = el('div', 't-r'), b = el('b'); b.innerHTML = html;
      r.append(b, el('span', 'key' + cls), el('span', '', name));
      return r;
    };
    const head = el('div', 't-h'); head.innerHTML = 'mass ' + sciHTML(Math.pow(10, x), 'kg');
    tip.replaceChildren(head, row('', sciHTML(Math.pow(10, lgC - x), 'm'), 'quantum blur'), row(' c', sciHTML(Math.pow(10, lgS + x), 'm'), 'horizon radius'));
    tip.hidden = false;
    const k = wrap.clientWidth / geo.W, left = px * k, tw = tip.offsetWidth;
    tip.style.left = Math.max(0, left + 12 + tw > wrap.clientWidth ? left - 12 - tw : left + 12) + 'px';
    tip.style.top = (geo.Y(lgLP) * k + 12) + 'px';
  }

  function update() {
    const x = +s.value, d = 2 * (xCross - x), k = Math.round(Math.abs(d));
    $('scale-m-out').innerHTML = sciHTML(Math.pow(10, x), 'kg');
    $('sc-blur').innerHTML = sciHTML(Math.pow(10, lgC - x), 'm');
    $('sc-hor').innerHTML = sciHTML(Math.pow(10, lgS + x), 'm');
    $('sc-ratio').innerHTML = Math.abs(d) < 2 ? sciHTML(Math.pow(10, d)) : pow10HTML(Math.round(d));
    const v = $('scale-verdict');
    if (d > 2) v.innerHTML = `The blur is about ${pow10HTML(k)} times wider than the horizon. This mass can never be squeezed inside its own horizon, so quantum theory can ignore its gravity.`;
    else if (d < -2) v.innerHTML = `The horizon is about ${pow10HTML(k)} times wider than the blur. Squeezed into a black hole, this mass has a horizon far outside its quantum blur, so general relativity describes the horizon on its own.`;
    else v.textContent = 'The two lengths are within a factor of 100 of each other. An object like this would be a quantum particle and a black hole at once. Neither theory can be ignored, and no tested theory covers the case.';
    document.querySelectorAll('[data-mass]').forEach((b) => b.setAttribute('aria-pressed', String(Math.abs(presetX(b) - x) < 0.03)));
    place();
  }
  const presetX = (b) => b.dataset.mass === 'cross' ? xCross : Math.log10(+b.dataset.mass);

  // table view: the same numbers for six landmarks
  const rows = [['Electron', 9.109e-31], ['Proton', 1.673e-27], ['Crossing point (15 μg)', Math.pow(10, xCross)], ['Person', 70], ['Earth', 5.972e24], ['Sun', 1.989e30]];
  const tb = $('scale-tbody');
  for (const [name, mass] of rows) {
    const x = Math.log10(mass), d = 2 * (xCross - x), tr = el('tr');
    tr.append(el('td', '', name));
    [sciHTML(mass, 'kg'), sciHTML(Math.pow(10, lgC - x), 'm'), sciHTML(Math.pow(10, lgS + x), 'm')].forEach((html, i) => { const td = el('td', i === 0 ? 'num opt' : 'num'); td.innerHTML = html; tr.append(td); });
    const last = el('td', 'opt');
    last.innerHTML = Math.abs(d) < 0.5 ? 'equal' : `${d > 0 ? 'blur' : 'horizon'}, by ${pow10HTML(Math.round(Math.abs(d)))}`;
    tr.append(last);
    tb.append(tr);
  }

  const xFromEvent = (e) => {
    const r = svg.getBoundingClientRect(), px = (e.clientX - r.left) / r.width * geo.W;
    return clamp(X0 + (px - geo.m.l) / geo.pw * (X1 - X0), X0, X1);
  };
  svg.addEventListener('pointermove', (e) => { if (e.pointerType === 'touch') return; hover = xFromEvent(e); place(); });
  svg.addEventListener('pointerleave', () => { hover = null; place(); });
  svg.addEventListener('pointerdown', (e) => { s.value = xFromEvent(e); if (e.pointerType !== 'touch') hover = +s.value; update(); });
  s.addEventListener('input', update);
  document.querySelectorAll('[data-mass]').forEach((b) => b.addEventListener('click', () => { s.value = presetX(b); update(); }));

  render();
  update();
  if (window.ResizeObserver) new ResizeObserver(() => { render(); }).observe(wrap);
}

/* ---------- 7. how much can a region hold ---------- */
function initHolo() {
  const s = $('holo-r'); if (!s) return;
  const LP = 1.616255e-35, CL = 2.99792458e8, GN = 6.6743e-11;
  const upd = () => {
    const lg = +s.value, R = Math.pow(10, lg), n = R / LP;
    const bits = Math.PI * n * n / Math.LN2;
    const cells = 4 / 3 * Math.PI * n * n * n;
    $('holo-r-out').innerHTML = sciHTML(R, 'm');
    $('holo-area').innerHTML = sciHTML(4 * Math.PI * R * R, 'm²');
    $('holo-bits').innerHTML = sciHTML(bits, 'bits');
    $('holo-vol').innerHTML = sciHTML(cells, 'bits');
    $('holo-mass').innerHTML = sciHTML(R * CL * CL / (2 * GN), 'kg');
    $('holo-note').innerHTML = `The volume count exceeds the proposed area limit by a factor of about ${pow10HTML(Math.round(Math.log10(cells / bits)))}. This ratio grows in proportion to the radius.`;
    document.querySelectorAll('[data-radius]').forEach((b) => b.setAttribute('aria-pressed', String(Math.abs(Math.log10(+b.dataset.radius) - lg) < 0.03)));
  };
  s.addEventListener('input', upd);
  document.querySelectorAll('[data-radius]').forEach((b) => b.addEventListener('click', () => { s.value = Math.log10(+b.dataset.radius); upd(); }));
  upd();
}

/* ---------- 8. choose the charges ---------- */
function initCharge() {
  const wrap = $('charge-chart'); if (!wrap) return;
  const svg = $('charge-svg'), tip = $('charge-tip'), su = $('ch-u'), se = $('ch-e'), nur = $('ch-nur');
  const NS = 'http://www.w3.org/2000/svg';
  const S = (tag, attrs = {}, text) => {
    const e = document.createElementNS(NS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    if (text != null) e.textContent = text;
    return e;
  };
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  // the charge n/d, in units of the W's charge, as a signed fraction in lowest terms
  const frac = (n, d) => {
    if (n === 0) return '0';
    const g = gcd(Math.abs(n), d), a = Math.abs(n) / g, b = d / g;
    return (n < 0 ? MINUS : '+') + (b === 1 ? a : a + '/' + b);
  };
  // Sliders count in twelfths of the W's charge: U = 12 q_u and E = 12 q_e.
  const U0 = 0, U1 = 16, E0 = -24, E1 = 0;
  const st = { nuR: false };
  let geo = null, mark = null, hover = null;

  // The anomaly sums over one family of left-handed fields, kept as whole numbers so that zero is exact.
  // Hypercharges times 12: quark pair U-6 (six fields), anti-up -U (three), anti-down 12-U (three),
  // lepton pair E+6 (two), anti-electron -E (one), and anti-neutrino -(E+12) if a right-handed neutrino exists.
  const sums = (U, E) => {
    let grav = 6 * (U - 6) - 3 * U - 3 * (U - 12) + 2 * (E + 6) - E;
    let cub = 6 * Math.pow(U - 6, 3) - 3 * Math.pow(U, 3) - 3 * Math.pow(U - 12, 3) + 2 * Math.pow(E + 6, 3) - Math.pow(E, 3);
    if (st.nuR) { grav -= E + 12; cub -= Math.pow(E + 12, 3); }
    return { weak: 3 * U + E - 12, grav, cub };   // in twelfths, twelfths and 1728ths of the unit
  };

  function render() {
    const W = Math.max(260, Math.round(wrap.clientWidth || 480)), H = W < 420 ? 300 : 350;
    const m = { l: 44, r: 14, t: 24, b: 44 };
    const pw = W - m.l - m.r, ph = H - m.t - m.b;
    const X = (u) => m.l + (u - U0) / (U1 - U0) * pw;
    const Y = (e) => m.t + (E1 - e) / (E1 - E0) * ph;
    geo = { W, H, m, pw, ph, X, Y };
    svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
    svg.replaceChildren();

    for (const [u, lab] of [[0, '0'], [4, '+1/3'], [8, '+2/3'], [12, '+1'], [16, '+4/3']]) {
      svg.append(S('line', { class: 'gridl', x1: X(u), x2: X(u), y1: m.t, y2: H - m.b }), S('text', { x: X(u), y: H - m.b + 17, 'text-anchor': 'middle' }, lab));
    }
    for (const [e, lab] of [[0, '0'], [-6, MINUS + '1/2'], [-12, MINUS + '1'], [-18, MINUS + '3/2'], [-24, MINUS + '2']]) {
      svg.append(S('line', { class: 'gridl', x1: m.l, x2: W - m.r, y1: Y(e), y2: Y(e) }), S('text', { x: m.l - 7, y: Y(e) + 4, 'text-anchor': 'end' }, lab));
    }
    svg.append(S('line', { class: 'axisl', x1: m.l, x2: W - m.r, y1: H - m.b, y2: H - m.b }), S('line', { class: 'axisl', x1: m.l, x2: m.l, y1: m.t, y2: H - m.b }));
    svg.append(S('text', { x: W - m.r, y: H - 6, 'text-anchor': 'end' }, 'up quark’s charge'));
    svg.append(S('text', { x: 2, y: 12 }, 'electron’s charge'));

    // gravity sum = 0: the neutrino is neutral. With a right-handed neutrino the sum is zero everywhere, so no line.
    if (!st.nuR) {
      svg.append(S('line', { class: 'ser sc', x1: X(U0), y1: Y(-12), x2: X(U1), y2: Y(-12) }));
      svg.append(S('text', { class: 'lab', x: X(U1) - 6, y: Y(-12) - 9, 'text-anchor': 'end' }, 'gravity sum = 0'));
    }
    // weak sum = 0: hydrogen is neutral, 3U + E = 12
    svg.append(S('line', { class: 'ser sq', x1: X(4), y1: Y(0), x2: X(12), y2: Y(-24) }));
    svg.append(S('text', { class: 'lab', x: X(12) - 18, y: Y(-24) - 10, 'text-anchor': 'end' }, 'weak sum = 0'));

    mark = { ghost: S('circle', { class: 'ghost', r: 7, visibility: 'hidden' }), dot: S('circle', { class: 'dot dk', r: 6 }) };
    svg.append(mark.ghost, mark.dot);
    place();
  }

  function place() {
    if (!geo || !mark) return;
    mark.dot.setAttribute('cx', geo.X(+su.value)); mark.dot.setAttribute('cy', geo.Y(+se.value));
    if (!hover) { mark.ghost.setAttribute('visibility', 'hidden'); tip.hidden = true; return; }
    const hx = geo.X(hover.U), hy = geo.Y(hover.E), h = sums(hover.U, hover.E);
    mark.ghost.setAttribute('visibility', 'visible');
    mark.ghost.setAttribute('cx', hx); mark.ghost.setAttribute('cy', hy);
    const row = (val, name) => { const r = el('div', 't-r'); r.append(el('b', '', val), el('span', '', name)); return r; };
    const zero = h.weak === 0 && h.grav === 0 && h.cub === 0;
    tip.replaceChildren(row(frac(hover.U, 12), 'up quark'), row(frac(hover.E, 12), 'electron'), el('div', 't-h', zero ? 'every sum is zero here' : 'some sum is not zero here'));
    tip.hidden = false;
    const k = wrap.clientWidth / geo.W, left = hx * k, top = hy * k, tw = tip.offsetWidth, th = tip.offsetHeight;
    tip.style.left = Math.max(0, left + 14 + tw > wrap.clientWidth ? left - 14 - tw : left + 14) + 'px';
    tip.style.top = Math.max(0, top - th - 12) + 'px';
  }

  function update() {
    const U = +su.value, E = +se.value, s = sums(U, E), hyd = 3 * U + E - 12;
    $('ch-u-out').textContent = frac(U, 12);
    $('ch-e-out').textContent = frac(E, 12);
    $('ch-qu').textContent = frac(U, 12);
    $('ch-qd').textContent = frac(U - 12, 12);
    $('ch-qe').textContent = frac(E, 12);
    $('ch-qn').textContent = frac(E + 12, 12);
    $('ch-qp').textContent = frac(3 * U - 12, 12);
    $('ch-qneu').textContent = frac(3 * U - 24, 12);
    $('ch-qh').textContent = frac(hyd, 12);
    $('ch-s1').textContent = frac(s.weak, 12);
    $('ch-s2').textContent = frac(s.grav, 12);
    $('ch-s3').textContent = s.cub === 0 ? '0' : (s.cub > 0 ? '+' : '') + fmt(s.cub / 1728, 3);
    const cell = (id, zero, text) => $(id).replaceChildren(el('span', 'status ' + (zero ? 'shown' : 'open'), text));
    cell('ch-r1', s.weak === 0, s.weak === 0 ? 'Balanced' : 'Off');
    cell('ch-r2', s.grav === 0, st.nuR ? 'Always balanced' : s.grav === 0 ? 'Balanced' : 'Off');
    cell('ch-r3', s.cub === 0, s.cub === 0 ? 'Balanced' : 'Off');

    const ok = s.weak === 0 && s.grav === 0 && s.cub === 0, ours = U === 8 && E === -12;
    let msg;
    if (ok && ours) {
      msg = st.nuR
        ? 'Every sum is zero. These are the charges measured in our world. With a right-handed neutrino they are no longer the only choice: every point on the blue line balances.'
        : 'Every sum is zero. These are the charges measured in our world, and no other choice on the chart balances.';
    } else if (ok) {
      msg = `Every sum is zero. A proton cancels an electron. The neutrino has charge ${frac(E + 12, 12)}. Each neutron contributes ${frac(3 * U - 24, 12)}, so deuterium carries that charge.`;
    } else if (s.weak !== 0) {
      msg = `A hydrogen atom would carry charge ${frac(hyd, 12)}, and probabilities would not add up to one.`;
    } else {
      msg = `Ordinary hydrogen is neutral. The neutrino has charge ${frac(E + 12, 12)}. Without a right-handed neutrino both the gravity and cubic sums fail.`;
    }
    $('ch-verdict').replaceChildren(el('span', 'tag ' + (ok ? 'ok' : 'no'), ok ? 'Consistent' : 'Inconsistent'), document.createTextNode(msg));
    document.querySelectorAll('[data-charge]').forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.charge === U + ',' + E)));
    place();
  }

  const fromEvent = (e) => {
    const r = svg.getBoundingClientRect();
    const px = (e.clientX - r.left) / r.width * geo.W, py = (e.clientY - r.top) / r.height * geo.H;
    return {
      U: clamp(Math.round(U0 + (px - geo.m.l) / geo.pw * (U1 - U0)), U0, U1),
      E: clamp(Math.round(E1 - (py - geo.m.t) / geo.ph * (E1 - E0)), E0, E1),
    };
  };
  const setTo = (p) => { su.value = p.U; se.value = p.E; update(); };
  svg.addEventListener('pointermove', (e) => {
    if (e.pointerType === 'touch') return;
    hover = fromEvent(e);
    if (e.buttons & 1) setTo(hover); else place();
  });
  svg.addEventListener('pointerleave', () => { hover = null; place(); });
  svg.addEventListener('pointerdown', (e) => { const p = fromEvent(e); if (e.pointerType !== 'touch') hover = p; setTo(p); });
  su.addEventListener('input', update);
  se.addEventListener('input', update);
  nur.addEventListener('click', () => { st.nuR = !st.nuR; nur.setAttribute('aria-pressed', String(st.nuR)); render(); update(); });
  document.querySelectorAll('[data-charge]').forEach((b) => b.addEventListener('click', () => {
    const [u, e] = b.dataset.charge.split(',').map(Number);
    setTo({ U: u, E: e });
  }));

  render();
  update();
  if (window.ResizeObserver) new ResizeObserver(() => { render(); }).observe(wrap);
}

/* ---------- Lean source viewer ---------- */
function initLean() {
  const pre = $('lean-src'), pick = $('lean-select'), filter = $('lean-filter');
  const pathEl = $('lean-path'), copy = $('lean-copy'), fig = $('fig-lean');
  if (!pre || !pick) return;
  let current = null, request = 0;
  const esc = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  const KW = /^(\s*)((?:private |protected |noncomputable |local )*(?:theorem|lemma|def|structure|abbrev|instance|namespace|section|end|import|open|variable|macro|set_option|attribute|run_cmd)(?![\w']))/;
  function render(text, line) {
    const lines = text.trimEnd().split('\n');
    let from = -1, to = -1;
    if (line) {
      const at = line - 1;
      if (!lines[at]) throw Error('Missing source line');
      to = at;
      while (to < lines.length - 1 && to - at < 24 && !/(\s:=(\s|$)|\bwhere\s*$)/.test(lines[to])) to++;
      from = at;
      while (from > 0 && /^\s*(set_option .* in|omit .* in|@\[.*\])\s*$/.test(lines[from - 1])) from--;
      if (from > 0 && /-\/\s*$/.test(lines[from - 1])) {
        let start = from - 1;
        while (start > 0 && from - start < 40 && !/^\s*\/--/.test(lines[start])) start--;
        if (/^\s*\/--/.test(lines[start])) from = start;
      }
    }
    let inDoc = false;
    pre.innerHTML = lines.map((source, i) => {
      if (/\/-/.test(source)) inDoc = true;
      const comment = inDoc || /^\s*--/.test(source);
      if (/-\//.test(source)) inDoc = false;
      const body = comment ? esc(source) : esc(source).replace(KW, '$1<span class="kw">$2</span>');
      const cls = 'l' + (comment ? ' cm' : '') + (i >= from && i <= to ? ' hit' : '');
      return '<span class="' + cls + '">' + body + '</span>';
    }).join('');
    pre.scrollTop = from >= 0 ? Math.max(0, pre.children[from].offsetTop - 14) : 0;
    pre.scrollLeft = 0;
    return lines.length;
  }

  async function load(url, type, options) {
    const response = await fetch(url, options);
    if (!response.ok) throw Error('Cannot load ' + url);
    return response[type]();
  }

  const revision = window.MAP_STATUS?.proofAudit?.snapshot;
  const catalogueURL = document.currentScript.dataset.src;
  const index = load('lean-sources.json?rev=' + (revision || 'main'), 'json', { cache: 'no-cache' });
  // The small index covers the essay and numbered results. A link from the
  // complete theorem directory may need its full, shared Lean catalogue.
  let catalogue;
  async function theoremLine(ref) {
    if (!catalogue) catalogue = new Promise((resolve, reject) => {
      const script = el('script');
      script.src = catalogueURL;
      script.onload = script.onerror = () => {
        script.remove();
        if (Array.isArray(window.MAP_THEOREMS) && window.MAP_THEOREM_AUDIT?.snapshot === revision) {
          resolve(new Map(window.MAP_THEOREMS));
        } else {
          catalogue = null;
          reject(Error('The theorem index could not load for this revision'));
        }
      };
      document.head.append(script);
    });
    return (await catalogue).get(ref);
  }
  function options(files, query) {
    const match = query.trim().toLowerCase();
    const groups = new Map();
    const list = document.createDocumentFragment();
    list.append(new Option('Choose a file', ''));
    for (const file of Object.keys(files)) {
      if (!file.toLowerCase().includes(match)) continue;
      const [layer, name] = file.split('/');
      if (!groups.has(layer)) {
        const group = el('optgroup');
        group.label = layer;
        groups.set(layer, group);
        list.append(group);
      }
      groups.get(layer).append(new Option(name + '.lean', file));
    }
    pick.replaceChildren(list);
    pick.disabled = !groups.size;
    if (!groups.size) pick.options[0].textContent = 'No matching files';
    if (current && current.file.toLowerCase().includes(match)) pick.value = current.file;
  }

  // Follow the declaration line exported by Lean, including when another
  // namespace in the same file declares a theorem with the same short name.
  async function show(file, ref) {
    const id = ++request;
    copy.disabled = true;
    pathEl.textContent = file + '.lean';
    pre.setAttribute('aria-busy', 'true');
    try {
      const { files, lines } = await index;
      if (id !== request) return;
      if (!Object.hasOwn(files, file)) throw Error('Unknown source file');
      const line = ref && (lines[ref] || await theoremLine(ref));
      if (id !== request) return;
      if (ref && !line) throw Error('Unknown declaration');
      if (ref && filter.value) {
        filter.value = '';
        options(files, '');
      }
      pick.value = file;
      if (file !== current?.file) pre.textContent = 'Loading source…';
      const text = file === current?.file ? current.text :
        await load('../lean/' + file + '.lean?rev=' + files[file], 'text');
      if (id !== request) return;
      const count = render(text, line);
      pathEl.textContent = file + '.lean · ' + (ref ? 'line ' + line + ' of ' : '') +
        count + (ref ? '' : ' lines');
      current = { file, text };
      copy.disabled = false;
    } catch (error) {
      if (id !== request) return;
      current = null;
      pre.textContent = 'Unable to open the Lean source. Select a file or try the proof again.';
    } finally {
      if (id === request) pre.removeAttribute('aria-busy');
    }
  }

  copy.disabled = true;
  copy.addEventListener('click', () => {
    if (!current) return;
    const done = msg => { copy.textContent = msg; setTimeout(() => { copy.textContent = 'Copy this file'; }, 1600); };
    try { navigator.clipboard.writeText(current.text).then(() => done('Copied'), () => done('Copy not allowed here')); }
    catch (err) { done('Copy not allowed here'); }
  });
  function jump(ref, behavior) {
    show(ref.split(':')[0], ref);
    fig.scrollIntoView({ behavior, block: 'start' });
  }
  index.then(({ files, lines }) => {
    for (const button of document.querySelectorAll('[data-lean]')) {
      const ref = button.dataset.lean;
      const link = el('a', 'ref', button.textContent);
      link.href = window.ProofLinks.lean(ref.split(':')[0] + '.lean', lines[ref], revision);
      link.target = '_blank';
      link.rel = 'noopener noreferrer';
      link.title = 'View on GitHub';
      button.replaceWith(link);
    }
    options(files, filter.value);
    filter.addEventListener('input', () => options(files, filter.value));
    pick.addEventListener('change', () => { if (pick.value) show(pick.value); });
    function linkedProof() {
      if (!location.hash.startsWith('#lean/')) return false;
      let ref;
      try { ref = decodeURIComponent(location.hash.slice(6)); } catch { return false; }
      if (!ref.includes(':') || !Object.hasOwn(files, ref.split(':')[0])) return false;
      jump(ref, 'instant');
      return true;
    }
    window.addEventListener('hashchange', linkedProof);
    if (!request && !linkedProof()) show('physics/Axioms');
  }).catch(() => {
    filter.disabled = pick.disabled = true;
    pre.textContent = 'Unable to load the Lean source index. Reload the page to try again.';
  });
}

/* ---------- boot ---------- */
for (const init of [initFlip, initDim, initTheories, initBloch, initPair, initCharge, initScale, initHolo, initLean]) {
  try { init(); } catch (err) { console.error(init.name, err); }
}
const refreshAll = () => refreshers.forEach((f) => { try { f(); } catch (err) { console.error(err); } });
new MutationObserver(refreshAll).observe(root, { attributes: true, attributeFilter: ['data-theme'] });
if (window.matchMedia) {
  const mq = window.matchMedia('(prefers-color-scheme: dark)');
  if (mq.addEventListener) mq.addEventListener('change', refreshAll);
}
if (window.renderMathInElement) {
  try {
    window.renderMathInElement(document.body, {
      delimiters: [{ left: '\\[', right: '\\]', display: true }, { left: '\\(', right: '\\)', display: false }],
      throwOnError: false,
    });
  } catch (err) { console.error(err); }
}
})();
