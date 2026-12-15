/* How the proof grew, commit by commit: four small multiples over one shared time axis, each with
   its own single y-axis. Lines step at commits; a crosshair across all panels reads every count. */
(function () {
  'use strict';
  const K = window.StatusKit;

  /* The panels and their series. Blue (checked) is what is done or checked by machine; ink is the
     total, or what is still to do. The pair was validated in both modes (see the report). */
  const PANELS = [
    { title: 'Lean theorems in the library',
      series: [{ key: 'theorems', name: 'Lean theorems', end: '', tone: 'done' }] },
    { title: 'Boxes on the map, and those checked by machine',
      series: [{ key: 'boxes', name: 'Boxes on the map', end: 'boxes', tone: 'total' },
        { key: 'checked', name: 'Checked by machine', end: 'checked', tone: 'done' }] },
    { title: 'Arrows with a Lean proof, and arrows between checked boxes still without one',
      series: [{ key: 'proofArrows', name: 'Arrows with a Lean proof', end: 'proved', tone: 'done' },
        { key: 'missingArrows', name: 'Arrows still without one', end: 'without', tone: 'total' }] },
    { title: 'Items on the list of things to prove: done and open',
      series: [{ key: 'todoDone', name: 'Items done', end: 'done', tone: 'done' },
        { key: 'todoOpen', name: 'Items still open', end: 'open', tone: 'total' }] }
  ];
  const toneColor = tone => tone === 'done' ? K.color('checked') : K.css('--ink');
  const NOW = 'working tree';
  const fmtN = v => v == null ? '' : Number(v).toLocaleString();
  const when = p => K.fmtDate(p.date);
  const commitLabel = p => p.sha === NOW ? 'this version' : p.sha;

  /* Spacing of the points: by clock time (default) or one even step per commit. */
  let even = false;

  function render(el, ctx) {
    const H = ((ctx.status || {}).history || []).filter(p => p && p.date);
    const columns = [
      { key: 'date', label: 'When', nowrap: true, fmt: (v, r) => when(r) },
      { key: 'sha', label: 'Commit', fmt: (v, r) => commitLabel(r) },
      { key: 'theorems', label: 'Lean theorems', num: true, fmt: fmtN },
      { key: 'files', label: 'Lean files', num: true, fmt: fmtN },
      { key: 'boxes', label: 'Boxes', num: true, fmt: fmtN },
      { key: 'checked', label: 'Checked by machine', num: true, fmt: fmtN },
      { key: 'proofArrows', label: 'Arrows with a Lean proof', num: true, fmt: fmtN },
      { key: 'missingArrows', label: 'Arrows still without one', num: true, fmt: fmtN },
      { key: 'todoDone', label: 'Items done', num: true, fmt: fmtN },
      { key: 'todoOpen', label: 'Items open', num: true, fmt: fmtN }
    ];
    if (H.length < 2) {
      el.append(K.el('p', { class: 'empty', text: 'No history yet: the counts need at least two points (run map/tools/status.js).' }));
      return { columns, rows: H };
    }

    /* the spacing toggle lives in the header, once */
    if (ctx.controls && !ctx.controls.querySelector('[data-history-even]')) {
      const b = K.el('button', { class: 'btn', type: 'button', 'data-history-even': '', 'aria-pressed': String(even),
        title: 'Space the commits evenly instead of by clock time', text: 'Even spacing' });
      b.addEventListener('click', () => {
        even = !even;
        b.setAttribute('aria-pressed', String(even));
        K.tip.hide();
        draw(el, ctx, H);
      });
      ctx.controls.prepend(b);
    }

    el.append(K.legend([
      { label: 'Done: checked by machine, proved in Lean, or ticked off', color: toneColor('done'), shape: 'line' },
      { label: 'Total, or still to do', color: toneColor('total'), shape: 'line' }
    ]));
    draw(el, ctx, H);
    return { columns, rows: H };
  }

  function draw(root, ctx, H) {
    const old = root.querySelector('svg.history');
    if (old) old.remove();
    const W = Math.max(270, Math.floor(ctx.width || 900));
    const narrow = W < 560;
    const font = '11px ' + K.css('--font-display');
    const fontB = '600 11px ' + K.css('--font-display');
    const titleFont = '700 12px ' + K.css('--font-display');
    const n = H.length, last = H[n - 1];
    const T = H.map(p => new Date(p.date).getTime());

    /* margins from the widest labels */
    const endText = (s, p) => [fmtN(p[s.key]), s.end].filter(Boolean).join(' ');
    let MR = 0;
    PANELS.forEach(P => P.series.forEach(s => {
      if (last[s.key] != null) MR = Math.max(MR, K.measure(endText(s, last), fontB) + 10);
    }));
    MR = Math.ceil(MR + 4);
    const yInfo = PANELS.map(P => {
      let max = 0;
      P.series.forEach(s => H.forEach(p => { if (p[s.key] != null) max = Math.max(max, p[s.key]); }));
      /* the nice scale that overshoots the data least, with at most five steps */
      let best = null;
      [3, 4, 5, 6].forEach(c => {
        const tk = K.ticks(0, max || 1, c);
        const step = tk.length > 1 ? tk[1] - tk[0] : (max || 1);
        while (tk[tk.length - 1] < max) tk.push(+(tk[tk.length - 1] + step).toFixed(10));
        if (tk.length - 1 <= 5 && (!best || tk[tk.length - 1] < best[best.length - 1])) best = tk;
      });
      return { max: best[best.length - 1], ticks: best };
    });
    const ML = Math.ceil(Math.max(...yInfo.map(y => K.measure(fmtN(y.max), font))) + 10);
    const x0 = ML, x1 = W - MR, PW = x1 - x0;
    const PH = narrow ? 84 : 100;

    /* x positions */
    const tx = K.scale(T[0], T[n - 1], x0, x1), ix = K.scale(0, n - 1, x0, x1);
    const X = H.map((p, i) => even ? ix(i) : tx(T[i]));

    /* vertical layout: title lines, plot, gap */
    let y = 4;
    const lay = PANELS.map(P => {
      const lines = K.wrap(P.title, W - 4, titleFont);
      const top = y + lines.length * 15 + 8;
      const L = { lines, titleY: y + 12, top, bottom: top + PH };
      y = L.bottom + 24;
      return L;
    });
    const plotTop = lay[0].top, plotBottom = lay[lay.length - 1].bottom;
    const height = plotBottom + 40;

    const svg = K.svg('svg', { class: 'history', width: W, height, role: 'group',
      'aria-label': 'Four step charts over the commit history: Lean theorems, boxes and checked boxes, arrows with and without a Lean proof, and items done and open on the list of things to prove. The table view lists every value.' });
    root.append(svg);

    /* x axis: clock ticks, or evenly spaced commit labels */
    const axisG = K.svg('g', { class: 'axis' });
    svg.append(axisG);
    const dayOf = t => new Date(t).toDateString();
    const timeLabel = t => new Date(t).toLocaleTimeString(undefined, { hour: 'numeric', minute: '2-digit' }).replace(':00', '');
    const dayLabel = t => new Date(t).toLocaleDateString(undefined, { month: 'short', day: 'numeric' });
    const xt = [];
    if (!even) {
      const minGap = 64, spanH = (T[n - 1] - T[0]) / 3.6e6;
      const step = [1, 2, 3, 4, 6, 12, 24].find(s => PW / (spanH / s) >= minGap) || 24;
      const d = new Date(T[0]); d.setMinutes(0, 0, 0);
      for (let t = d.getTime(); t <= T[n - 1]; t += 3.6e6) {
        const h = new Date(t).getHours();
        if (t >= T[0] && h % step === 0) xt.push({ x: tx(t), t });
      }
    } else {
      const every = Math.max(1, Math.ceil(70 / (PW / Math.max(1, n - 1))));
      for (let i = 0; i < n; i += every) xt.push({ x: ix(i), t: T[i] });
    }
    let prevDay = null, prevRight = -Infinity;
    xt.forEach(k => {
      const anchor = k.x - x0 < 20 ? 'start' : (x1 - k.x < 20 ? 'end' : 'middle');
      const w = Math.max(K.measure(timeLabel(k.t), font), K.measure(dayLabel(k.t), font));
      const left = anchor === 'start' ? k.x : anchor === 'end' ? k.x - w : k.x - w / 2;
      if (left < prevRight + 10) return;
      prevRight = left + w;
      axisG.append(K.svg('line', { x1: k.x, x2: k.x, y1: plotBottom, y2: plotBottom + 4 }));
      svg.append(K.svg('text', { x: k.x, y: plotBottom + 16, 'text-anchor': anchor, text: timeLabel(k.t) }));
      if (dayOf(k.t) !== prevDay) {
        svg.append(K.svg('text', { x: k.x, y: plotBottom + 30, 'text-anchor': anchor, class: 'ink', text: dayLabel(k.t) }));
        prevDay = dayOf(k.t);
      }
    });

    /* panels */
    const hoverDots = [];
    PANELS.forEach((P, pi) => {
      const L = lay[pi], yi = yInfo[pi];
      const ys = K.scale(0, yi.max, L.bottom, L.top);
      L.lines.forEach((ln, li) => svg.append(K.svg('text', { class: 'title', x: 0, y: L.titleY + li * 15, text: ln })));
      const grid = K.svg('g', { class: 'grid' });
      svg.append(grid);
      /* where ticks sit closer than 20px, every other one keeps its number */
      const every = PH / (yi.ticks.length - 1) < 20 ? 2 : 1;
      yi.ticks.forEach((v, ti) => {
        if (v > 0) grid.append(K.svg('line', { x1: x0, x2: x1, y1: ys(v), y2: ys(v) }));
        if (ti % every === 0) svg.append(K.svg('text', { x: x0 - 6, y: ys(v) + 4, 'text-anchor': 'end', text: fmtN(v) }));
      });
      svg.append(K.svg('line', { class: 'axis', x1: x0, x2: x1, y1: L.bottom, y2: L.bottom }));

      /* where a measure starts late, say so in the empty stretch */
      const starts = P.series.map(s => H.findIndex(p => p[s.key] != null));
      const s0 = Math.min(...starts.filter(i => i >= 0));
      if (s0 > 0) {
        const note = 'not counted before ' + H[s0].sha;
        if (X[s0] - x0 - 12 >= K.measure(note, font))
          svg.append(K.svg('text', { x: (x0 + X[s0]) / 2, y: (L.top + L.bottom) / 2 + 4, 'text-anchor': 'middle', text: note }));
      }

      /* the largest single-commit jump of a one-series panel, labeled once */
      if (P.series.length === 1) {
        const s = P.series[0];
        let best = -1, gain = 0;
        for (let i = 1; i < n; i++) {
          const a = H[i - 1][s.key], b = H[i][s.key];
          if (a != null && b != null && b - a > gain) { gain = b - a; best = i; }
        }
        if (best > 0 && gain >= 0.15 * (last[s.key] || 1)) {
          const label = '+' + fmtN(gain) + ' in commit ' + H[best].sha;
          const w = K.measure(label, font), yb = ys(H[best][s.key]), ya = ys(H[best - 1][s.key]);
          if (X[best] - 6 - w >= x0 && ya - yb >= 14)
            svg.append(K.svg('text', { x: X[best] - 6, y: yb + 10, 'text-anchor': 'end', text: label }));
          else {
            /* to the right, above the highest point the line reaches under the label */
            let top = yb;
            for (let i = best; i < n && X[i] <= X[best] + 6 + w; i++) if (H[i][s.key] != null) top = Math.min(top, ys(H[i][s.key]));
            if (X[best] + 6 + w <= x1 && top - 6 - L.top >= 10)
              svg.append(K.svg('text', { x: X[best] + 6, y: top - 6, text: label }));
          }
        }
      }

      /* step lines, then end labels pushed apart if they would touch */
      const ends = [];
      P.series.forEach(s => {
        let d = '', on = false;
        H.forEach((p, i) => {
          const v = p[s.key];
          if (v == null) { on = false; return; }
          d += on ? ` H${X[i].toFixed(1)} V${ys(v).toFixed(1)}` : `M${X[i].toFixed(1)} ${ys(v).toFixed(1)}`;
          on = true;
        });
        if (!d) return;
        svg.append(K.svg('path', { d, fill: 'none', stroke: toneColor(s.tone), 'stroke-width': 2,
          'stroke-linejoin': 'round', 'stroke-linecap': 'round' }));
        if (last[s.key] != null) ends.push({ s, y: ys(last[s.key]) + 4 });
        hoverDots.push({ s, ys, dot: null });
      });
      ends.sort((a, b) => a.y - b.y);
      for (let i = 1; i < ends.length; i++) if (ends[i].y - ends[i - 1].y < 13) {
        const mid = (ends[i].y + ends[i - 1].y) / 2;
        ends[i - 1].y = mid - 6.5; ends[i].y = mid + 6.5;
      }
      ends.forEach(e => {
        const t = K.svg('text', { x: x1 + 6, y: e.y });
        t.append(K.svg('tspan', { style: 'fill:var(--ink);font-weight:600', text: fmtN(last[e.s.key]) }));
        if (e.s.end) t.append(K.svg('tspan', { text: ' ' + e.s.end }));
        svg.append(t);
      });
    });

    /* crosshair, hover dots, and one hit area over every panel */
    const xh = K.svg('line', { class: 'axis', x1: 0, x2: 0, y1: plotTop - 4, y2: plotBottom, visibility: 'hidden',
      style: 'stroke:var(--muted)' });
    svg.append(xh);
    hoverDots.forEach(h => {
      h.dot = K.svg('circle', { r: 4, fill: toneColor(h.s.tone), stroke: K.css('--surface'), 'stroke-width': 2, visibility: 'hidden' });
      svg.append(h.dot);
    });
    let idx = n - 1;
    const hit = K.svg('rect', { x: x0 - 8, y: plotTop - 8, width: PW + 16, height: plotBottom - plotTop + 16,
      fill: 'transparent', tabindex: 0, style: 'cursor:crosshair;outline:none',
      'aria-label': 'Commit history. Use the left and right arrow keys to step through the commits.' });
    svg.append(hit);

    function show(i) {
      idx = i;
      xh.setAttribute('x1', X[i]); xh.setAttribute('x2', X[i]); xh.setAttribute('visibility', 'visible');
      hoverDots.forEach(h => {
        const v = H[i][h.s.key];
        if (v == null) { h.dot.setAttribute('visibility', 'hidden'); return; }
        h.dot.setAttribute('cx', X[i]); h.dot.setAttribute('cy', h.ys(v)); h.dot.setAttribute('visibility', 'visible');
      });
    }
    function hide() {
      xh.setAttribute('visibility', 'hidden');
      hoverDots.forEach(h => h.dot.setAttribute('visibility', 'hidden'));
    }
    function html() {
      const p = H[idx], q = idx > 0 ? H[idx - 1] : null;
      const key = c => `<i class="sw line" style="color:${c}"></i>`;
      let out = `<b>${K.esc(when(p))}</b><div class="k">${p.sha === NOW ? 'this version of the page' : 'commit ' + K.esc(p.sha)}</div>`;
      PANELS.forEach(P => P.series.forEach(s => {
        const v = p[s.key], u = q ? q[s.key] : null;
        const delta = v != null && u != null && v !== u ? ` (${v > u ? '+' : ''}${fmtN(v - u)})` : '';
        out += `<div class="row"><span class="k">${key(toneColor(s.tone))}${K.esc(s.name)}</span><span>${v == null ? 'not counted yet' : K.esc(fmtN(v) + delta)}</span></div>`;
      }));
      return out;
    }
    function nearest(clientX) {
      const r = svg.getBoundingClientRect(), x = clientX - r.left;
      let best = 0;
      for (let i = 1; i < n; i++) if (Math.abs(X[i] - x) <= Math.abs(X[best] - x)) best = i;
      return best;
    }
    function at(i) {
      const r = svg.getBoundingClientRect();
      return { clientX: r.left + X[i], clientY: r.top + plotTop + 8, type: 'key' };
    }
    /* live: the tooltip follows the nearest commit as the pointer moves */
    K.hover(hit, e => { show(e && e.clientX != null && e.type !== 'focus' ? nearest(e.clientX) : idx); return html(); },
      null, hide, { live: true });
    hit.addEventListener('focus', () => K.tip.show(at(idx), html()));
    hit.addEventListener('keydown', e => {
      let i = idx;
      if (e.key === 'ArrowLeft') i = Math.max(0, idx - 1);
      else if (e.key === 'ArrowRight') i = Math.min(n - 1, idx + 1);
      else if (e.key === 'Home') i = 0;
      else if (e.key === 'End') i = n - 1;
      else return;
      e.preventDefault();
      show(i); K.tip.show(at(i), html());
    });
  }

  StatusPage.add({
    id: 'history', order: 50, short: 'History',
    /* A checkable title and lede, from the first and last points of the history. */
    title(ctx) {
      const H = (ctx.status || {}).history || [];
      if (H.length < 2) return 'How the proof grew, commit by commit';
      const first = k => H.find(p => p[k] != null) || {}, last = H[H.length - 1];
      const th0 = first('theorems').theorems, pa0 = first('proofArrows').proofArrows;
      return `Lean theorems grew from ${fmtN(th0)} to ${fmtN(last.theorems)}` +
        (pa0 != null && last.proofArrows != null ? `, and arrows with a Lean proof from ${fmtN(pa0)} to ${fmtN(last.proofArrows)}` : '');
    },
    lede(ctx) {
      const H = (ctx.status || {}).history || [];
      if (H.length < 2) return 'Each line steps where a commit changed a count.';
      const first = k => H.find(p => p[k] != null) || {}, last = H[H.length - 1];
      const ma0 = first('missingArrows').missingArrows;
      let s = 'Each line steps where a commit changed a count, over ' + (H.length - 1) + ' commits and this version.';
      if (ma0 != null && last.missingArrows != null) s += ' Arrows between checked boxes with no Lean proof yet ' +
        (ma0 === last.missingArrows ? `stayed at ${fmtN(ma0)}.` : `went from ${fmtN(ma0)} to ${fmtN(last.missingArrows)}.`);
      return K.esc(s) + ' Compare with the <a href="../">map</a> as it stands now.';
    },
    get how() {
      const H = ((window.MAP_STATUS || {}).history || []);
      const a = H.find(p => p.proofArrows != null);
      return 'Each point is a commit on the main branch, read back with git by map/tools/status.js; the last point is ' +
        'this version of the page, counted when it was published. Theorems are the lines that declare a theorem or lemma in the Lean library, outside comments (in this version, only ' +
        'modules the library imports), so the last point matches the count the map gives. Boxes come from the map’s data files, arrows from the index of Lean proofs in map/formal.js' +
        (a && a.sha !== NOW ? ', which first appears at commit ' + K.esc(a.sha) : '') + ', and items from the ticked and unticked lines of TODO.md. ' +
        'A count that a commit did not have yet is left out, so its line starts later. Each panel has its own scale from zero; times are in your ' +
        'time zone. Hover, or focus the chart and use the arrow keys, to read every count at a commit; "Even spacing" gives each commit the same width.';
    },
    render
  });
})();
