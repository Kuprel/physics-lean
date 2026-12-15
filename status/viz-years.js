/* The literature timeline: every box that cites a work, placed at the year of the first work it cites,
   in a row for its part of the derivation. Dots that share a year are stacked as a beeswarm. */
(function () {
  'use strict';
  const K = window.StatusKit;

  const BREAK = 1900;          /* years before this are squeezed into a short segment when present */
  const R = 5.5;               /* dot radius: an 11px mark with a 2px outline */
  const GAP = 15;              /* distance between dot centers: mark, outline and a 2px surface gap */
  const ROW_HEAD = 22;         /* the row label above each band */
  const ROW_PAD = 8;
  /* The map's outline styles, measured on a circle of pathLength 24. */
  const DASH = { checked: null, axiom: null, assumed: '2 1', open: '3 1', cited: '0 3' };
  const ORDER = ['checked', 'assumed', 'cited', 'open', 'axiom'];

  const yearOf = w => { const y = parseInt(String(w && w.y), 10); return isFinite(y) ? y : null; };
  const workLine = w => [w.a, w.t, w.v].filter(Boolean).join(', ') + (yearOf(w) ? ' (' + yearOf(w) + ')' : '');
  const median = a => { const s = a.slice().sort((p, q) => p - q), m = s.length >> 1;
    return s.length % 2 ? s[m] : Math.round((s[m - 1] + s[m]) / 2); };

  /* Place dots that share a row so none overlap: each goes to the free height nearest the center line. */
  function swarm(items) {
    const placed = [];
    items.forEach(it => {
      const near = placed.filter(p => Math.abs(p.x - it.x) < GAP);
      const cands = [0];
      near.forEach(p => { const h = Math.sqrt(GAP * GAP - (p.x - it.x) ** 2); cands.push(p.dy + h, p.dy - h); });
      cands.sort((a, b) => Math.abs(a) - Math.abs(b) || a - b);
      it.dy = cands.find(c => near.every(p => (p.x - it.x) ** 2 + (p.dy - c) ** 2 >= GAP * GAP - 0.01));
      placed.push(it);
    });
  }

  /* A year scale, linear, with an optional compressed segment before BREAK set off by a gap. */
  function makeScale(lo, hi, x0, x1) {
    const broken = lo < BREAK - 10;
    if (!broken) {
      const d0 = Math.floor((lo - 3) / 10) * 10, d1 = hi + 3;
      const s = K.scale(d0, d1, x0, x1);
      return { broken, d0, d1, x: s, segs: [{ d0, d1, a: x0, b: x1 }] };
    }
    const breakGap = 14, wL = Math.max(56, Math.round((x1 - x0) * 0.15));
    const l0 = Math.floor((lo - 5) / 50) * 50;
    const left = { d0: l0, d1: BREAK, a: x0, b: x0 + wL };
    const right = { d0: BREAK, d1: hi + 3, a: x0 + wL + breakGap, b: x1 };
    const sl = K.scale(left.d0, left.d1, left.a, left.b), sr = K.scale(right.d0, right.d1, right.a, right.b);
    return { broken, d0: l0, d1: right.d1, x: y => (y < BREAK ? sl(y) : sr(y)), segs: [left, right], gapAt: x0 + wL + breakGap / 2 };
  }
  /* Ticks for one segment: the smallest round step whose labels sit at least minPx apart. */
  function segTicks(seg, steps, minPx) {
    const per = (seg.b - seg.a) / (seg.d1 - seg.d0);
    const step = steps.find(s => s * per >= minPx) || steps[steps.length - 1];
    const out = [];
    for (let v = Math.ceil(seg.d0 / step) * step; v <= seg.d1; v += step) out.push(v);
    return { step, ticks: out };
  }

  function render(el, ctx) {
    const model = ctx.model, info = model.info;
    const columns = [
      { key: 'title', label: 'Box', link: r => K.mapLink(r.id) },
      { key: 'status', label: 'Status' },
      { key: 'year', label: 'Year', num: true },
      { key: 'work', label: 'Work', link: r => r.url || null }
    ];
    const items = [], undated = [];
    model.nodes.forEach(n => {
      const i = info[n.id];
      if (!i || !i.works || !i.works.length) return;
      const year = yearOf(i.works[0]);
      if (year == null) { undated.push(n); return; }
      items.push({ n, id: n.id, cat: K.boxCat(n.k), part: i.part, year, works: i.works });
    });
    const rows = items.slice().sort((p, q) => p.year - q.year || p.n.t.localeCompare(q.n.t)).map(it => ({
      id: it.id, title: it.n.t, status: K.CATS[it.cat].label, year: it.year,
      work: workLine(it.works[0]), url: it.works[0].u || null }));

    if (!items.length) {
      el.append(K.el('p', { class: 'empty', text: 'Citations are being added to the boxes; this chart fills in when they are.' }));
      return null;
    }

    /* legend: the statuses present, in the fixed order, each with its count and the map's outline */
    const counts = {};
    items.forEach(it => { counts[it.cat] = (counts[it.cat] || 0) + 1; });
    el.append(K.legend(ORDER.filter(c => counts[c]).map(c => ({
      label: K.CATS[c].label, cat: c, count: counts[c], fillColor: c === 'axiom' ? K.css('--surface') : K.wash(c),
      shape: 'dot' + (({ dashed: ' dashed', dotted: ' dotted' })[K.CATS[c].outline] || '') }))));

    const W = Math.max(270, ctx.width), x0 = 12, x1 = W - 14;
    const years = items.map(it => it.year);
    const sc = makeScale(Math.min(...years), Math.max(...years), x0, x1);
    items.forEach(it => { it.x = sc.x(it.year); });

    /* rows, one per part in reading order */
    const AXIS = 26;
    let y = AXIS + 4;
    const fontRow = '600 12px ' + K.css('--font-display'), fontNote = '11px ' + K.css('--font-display');
    const bands = model.PARTS.map(p => {
      const mine = items.filter(it => it.part === p.key).sort((a, b) => a.year - b.year || a.n.t.localeCompare(b.n.t));
      swarm(mine);
      /* the row's label, then its direct label: how many boxes and their median year, on a second line if need be */
      const note = mine.length ? K.plural(mine.length, 'box', 'boxes') + ', median year ' + median(mine.map(m => m.year))
        : 'no box here cites a work yet';
      const two = K.measure(p.label, fontRow) + 8 + K.measure(note, fontNote) > x1 - x0;
      const head = two ? ROW_HEAD + 14 : ROW_HEAD;
      const lo = mine.length ? Math.min(...mine.map(m => m.dy)) : 0, hi = mine.length ? Math.max(...mine.map(m => m.dy)) : 0;
      const top = y, plotH = mine.length ? hi - lo + GAP + ROW_PAD : 18;
      const cy = top + head + (mine.length ? -lo + GAP / 2 + ROW_PAD / 2 : 0);
      mine.forEach(m => { m.y = cy + m.dy; });
      y = top + head + plotH + 6;
      return { p, mine, top, cy, note, two, bottom: y };
    });
    const H = y + AXIS;

    const svg = K.svg('svg', { width: W, height: H, viewBox: `0 0 ${W} ${H}`, role: 'group',
      'aria-label': 'Each box that cites a work, placed at the year of the first work it cites, in a row for its part' });
    const grid = K.svg('g', { class: 'grid' }), axes = K.svg('g', { class: 'axis' }), labels = K.svg('g');
    svg.append(grid, axes, labels);

    /* x axis at top and bottom, with a break between the segments when there are two */
    const plotTop = AXIS, plotBot = H - AXIS;
    sc.segs.forEach((seg, si) => {
      const t = segTicks(seg, si === 0 && sc.broken ? [50, 100, 200, 300] : [10, 20, 25, 50], 44);
      t.ticks.forEach((v, ti) => {
        const tx = sc.x(v);
        grid.append(K.svg('line', { x1: tx, x2: tx, y1: plotTop, y2: plotBot }));
        const anchor = tx - x0 < 14 ? 'start' : x1 - tx < 14 ? 'end' : 'middle';
        if (sc.broken && si === 0 && sc.segs[0].b - tx < 18) return;
        [plotTop - 10, plotBot + 17].forEach(ty => labels.append(K.svg('text', { x: tx, y: ty, 'text-anchor': anchor,
          'font-variant-numeric': 'tabular-nums', text: String(v) })));
      });
      [plotTop, plotBot].forEach(ay => axes.append(K.svg('line', { x1: seg.a, x2: seg.b, y1: ay, y2: ay })));
    });
    if (sc.broken) {
      [plotTop, plotBot].forEach(ay => {
        [-3, 3].forEach(dx => axes.append(K.svg('line', { x1: sc.gapAt + dx - 2.5, x2: sc.gapAt + dx + 2.5, y1: ay + 4, y2: ay - 4 })));
      });
    }

    /* row labels */
    bands.forEach((b, i) => {
      if (i > 0) grid.append(K.svg('line', { x1: x0, x2: x1, y1: b.top - 3, y2: b.top - 3 }));
      const lab = K.svg('text', { x: x0, y: b.top + 14 });
      lab.append(K.svg('tspan', { text: K.clip(b.p.label, x1 - x0, fontRow), style: 'fill:var(--ink);font-weight:600;font-size:12px' }));
      if (b.two) lab.append(K.svg('tspan', { x: x0, dy: 15, text: b.note }));
      else lab.append(K.svg('tspan', { dx: 8, text: b.note }));
      labels.append(lab);
    });

    /* the dots: a surface ring, a wash fill and the map's outline in the status color */
    const marks = K.svg('g'), hl = K.svg('circle', { r: R + 5, fill: 'none', stroke: K.css('--ink'), 'stroke-width': 1.5,
      visibility: 'hidden', 'pointer-events': 'none' });
    const tipHtml = it => {
      const w0 = it.works[0], more = it.works.slice(1);
      return `<b>${K.esc(it.n.t)}</b>` +
        K.tipRow('Status', K.CATS[it.cat].label, it.cat) +
        K.tipRow('First published', String(it.year)) +
        `<div style="margin-top:.35rem">${K.esc(w0.a || '')}${w0.a ? ', ' : ''}` +
        (w0.u ? `<a href="${K.esc(w0.u)}">${K.esc(w0.t || 'untitled')}</a>` : K.esc(w0.t || 'untitled')) +
        `${w0.v ? ', ' + K.esc(w0.v) : ''}${yearOf(w0) ? ' (' + yearOf(w0) + ')' : ''}</div>` +
        (more.length ? `<div class="k" style="margin-top:.3rem">Also cites ${more.slice(0, 3).map(w =>
          K.esc((w.a || '').split(/,| and /)[0]) + ' ' + (yearOf(w) || '')).join('; ')}${more.length > 3 ? ' and ' +
          (more.length - 3) + ' more' : ''}</div>` : '') +
        `<div class="k" style="margin-top:.35rem">Click to open the box on the map. The table view links each work.</div>`;
    };
    const show = it => { hl.setAttribute('cx', it.x); hl.setAttribute('cy', it.y); hl.setAttribute('visibility', 'visible'); };
    const hide = () => hl.setAttribute('visibility', 'hidden');
    items.forEach(it => {
      const c = K.color(it.cat);
      const a = K.svg('a', { href: K.mapLink(it.id), 'pointer-events': 'none',
        'aria-label': `${it.n.t}. ${K.CATS[it.cat].label}. First published ${it.year}: ${workLine(it.works[0])}` });
      a.append(K.svg('circle', { cx: it.x, cy: it.y, r: R + 3, fill: K.css('--surface') }));
      a.append(K.svg('circle', { cx: it.x, cy: it.y, r: R, fill: it.cat === 'axiom' ? K.css('--surface') : K.wash(it.cat), stroke: c,
        'stroke-width': 2, pathLength: 24, 'stroke-dasharray': DASH[it.cat], 'stroke-linecap': it.cat === 'cited' ? 'round' : null }));
      K.hover(a, () => tipHtml(it), () => show(it), hide);
      it.a = a;
      marks.append(a);
    });
    svg.append(marks, hl);

    /* the pointer finds the nearest dot within reach, so a reader need not land on a 10px mark */
    const layer = K.svg('rect', { x: 0, y: 0, width: W, height: H, fill: 'transparent' });
    let cur = null;
    const nearest = e => {
      const r = svg.getBoundingClientRect(), px = (e.clientX - r.left) * W / r.width, py = (e.clientY - r.top) * H / r.height;
      let best = null, bd = 16 * 16;
      items.forEach(it => { const d = (it.x - px) ** 2 + (it.y - py) ** 2; if (d < bd) { bd = d; best = it; } });
      return best;
    };
    layer.addEventListener('mousemove', e => {
      const it = nearest(e);
      if (it !== cur) {
        cur = it;
        if (it) { K.tip.show(e, tipHtml(it)); show(it); } else { K.tip.hide(); hide(); }
      } else if (it) K.tip.move(e);
      layer.style.cursor = it ? 'pointer' : 'default';
    });
    layer.addEventListener('mouseleave', () => { cur = null; K.tip.hide(); hide(); });
    layer.addEventListener('click', e => {
      const it = nearest(e);
      if (!it) return;
      if (e.metaKey || e.ctrlKey) window.open(K.mapLink(it.id), '_blank', 'noopener');
      else location.href = K.mapLink(it.id);
    });
    svg.append(layer);
    el.append(svg);

    if (undated.length) el.append(K.el('p', { class: 'how', html: (undated.length === 1 ? 'One box cites a work with no year yet and is left out: '
      : undated.length + ' boxes cite a work with no year yet and are left out: ') + undated.map(n => `<a href="${K.mapLink(n.id)}">${K.esc(n.t)}</a>`).join(', ') + '.' }));
    return { columns, rows };
  }

  StatusPage.add({
    id: 'years', order: 60, short: 'Publication years',
    /* A checkable title: the parts of the derivation with the oldest and the newest median year. */
    title(ctx) {
      const m = ctx.model, rows = m.PARTS.filter(p => p.key !== 'axioms').map(p => ({ name: p.label.split(/[:(]/)[0].trim(),
        ys: m.nodes.filter(n => m.info[n.id].part === p.key).map(n => yearOf(m.info[n.id].works[0])).filter(y => y != null) }))
        .filter(r => r.ys.length >= 3).map(r => Object.assign(r, { med: median(r.ys) })).sort((p, q) => p.med - q.med);
      if (rows.length < 2) return 'When each result was first published';
      const a = rows[0], b = rows[rows.length - 1];
      return `${a.name} rests on the oldest work, median year ${a.med}; ${b.name.replace(/^(Part|The)\b/, w => w.toLowerCase())} on the newest, ${b.med}`;
    },
    lede: 'Each dot is a box on the map, placed at the year of the first work it cites. Look for how far back each part of the derivation reaches, and for the dashed and dotted rings: boxes that are assumed, cited or open rather than checked by machine.',
    how: 'A box’s year is the publication year of the first work in its list of citations; boxes that cite nothing are not drawn. Dots that would overlap are stacked above and below their row’s center line, so every dot keeps its exact year. The axis is linear, with a tick every ten to fifty years as the width allows. When some works are older than 1900, the years before 1900 are squeezed into a short segment on the left, set off by a break in the axis and ticked every 50 years or more, so the crowded twentieth century keeps its room. Each row’s label gives its number of dots and their median year.',
    render
  });
})();
