/* The Lean library treemap: every module is a rectangle with area proportional to its theorem count,
   framed by the part of the map whose boxes cite it, and colored by the share of its theorems that
   some box's proof reaches. The squarified layout is written here by hand. */
(function () {
  'use strict';
  const K = window.StatusKit;

  const SUPPORT = { key: 'support', label: 'Supporting library', short: 'Supporting library' };
  /* Short names for the frame headings; the full part name is in the tooltip and the table. */
  const SHORT = { axioms: 'Axioms', one: 'Part one: quantum theory', two: 'Part two: particles, forces and gravity',
    edge: 'The edge: horizons and the area bound', ads: 'Anti-de Sitter space', open: 'Open problems' };
  const TINY = { axioms: 'Axioms', one: 'Part one', two: 'Part two', edge: 'The edge', ads: 'Anti-de Sitter',
    open: 'Open', support: 'Supporting' };
  /* How the lede names the largest frame. */
  const SPOKEN = { axioms: 'the axioms', one: 'part one (quantum theory)', two: 'part two (particles, forces and gravity)',
    edge: 'the edge (horizons and the area bound)', ads: 'anti-de Sitter space', open: 'the open problems',
    support: 'the supporting library' };
  const HEAD = 22;      /* the heading strip of a frame */
  const PAD = 3;        /* frame to tiles, and half the space between frames */
  const GAP = 2;        /* surface gap between tiles */

  const pct = (a, b) => b ? Math.round(100 * a / b) + '%' : 'none';
  const num = v => Number(v || 0).toLocaleString();

  /* The groups: each module goes to the part of most of the boxes that cite it (ties go to the
     earlier part in reading order); a module no box cites goes to the supporting library. */
  function groupsOf(model, status) {
    const parts = model.PARTS.map(p => ({ key: p.key, label: p.label, short: SHORT[p.key] || p.label }))
      .concat([SUPPORT]);
    const order = {}; parts.forEach((p, i) => { order[p.key] = i; });
    const groups = parts.map(p => Object.assign({ mods: [], total: 0, used: 0 }, p));
    (status.modules || []).forEach(m => {
      const boxes = (m.boxes || []).filter(id => model.info[id]);
      const count = {};
      boxes.forEach(id => { const p = model.info[id].part; count[p] = (count[p] || 0) + 1; });
      const keys = Object.keys(count).sort((a, b) => count[b] - count[a] || order[a] - order[b]);
      const g = groups[order[keys.length ? keys[0] : SUPPORT.key]];
      const mod = { name: m.module, theorems: m.theorems || 0, used: Math.min(m.used || 0, m.theorems || 0),
        defs: m.defs || 0, lines: m.lines || 0, boxes, group: g };
      mod.share = mod.theorems ? mod.used / mod.theorems : 0;
      g.mods.push(mod); g.total += mod.theorems; g.used += mod.used;
    });
    groups.forEach(g => g.mods.sort((a, b) => b.theorems - a.theorems || a.name.localeCompare(b.name)));
    return groups.filter(g => g.mods.length);
  }
  function summary(ctx) {
    if (!ctx || !ctx.status || !(ctx.status.modules || []).length) return null;
    const groups = groupsOf(ctx.model, ctx.status);
    const mods = [].concat(...groups.map(g => g.mods));
    const total = mods.reduce((a, m) => a + m.theorems, 0), used = mods.reduce((a, m) => a + m.used, 0);
    const big = groups.slice().sort((a, b) => b.total - a.total)[0];
    const low = mods.filter(m => m.theorems).sort((a, b) => a.share - b.share || b.theorems - a.theorems)[0];
    return { groups, mods, total, used, big, low };
  }

  /* Squarified treemap (Bruls, Huizing and van Wijk): items {v} get r = {x, y, w, h} inside the rectangle. */
  function squarify(items, x, y, w, h) {
    const list = items.filter(i => i.v > 0).sort((a, b) => b.v - a.v);
    items.forEach(i => { i.r = { x, y, w: 0, h: 0 }; });
    const sum = list.reduce((a, i) => a + i.v, 0);
    if (!sum || w <= 0 || h <= 0) return;
    const k = w * h / sum;
    const cells = list.map(i => ({ it: i, a: i.v * k }));
    let rx = x, ry = y, rw = w, rh = h, row = [];
    const worst = (r, side) => {
      let s = 0, mx = 0, mn = Infinity;
      r.forEach(c => { s += c.a; mx = Math.max(mx, c.a); mn = Math.min(mn, c.a); });
      return Math.max(side * side * mx / (s * s), (s * s) / (side * side * mn));
    };
    const place = r => {
      const s = r.reduce((a, c) => a + c.a, 0);
      if (rw >= rh) {           /* a column on the left */
        const cw = Math.min(rw, s / rh); let cy = ry;
        r.forEach(c => { const ch = c.a / cw; c.it.r = { x: rx, y: cy, w: cw, h: ch }; cy += ch; });
        rx += cw; rw -= cw;
      } else {                  /* a row along the top */
        const chh = Math.min(rh, s / rw); let cx = rx;
        r.forEach(c => { const cw = c.a / chh; c.it.r = { x: cx, y: ry, w: cw, h: chh }; cx += cw; });
        ry += chh; rh -= chh;
      }
    };
    cells.forEach(c => {
      const side = Math.min(rw, rh);
      if (!row.length || worst(row.concat([c]), side) <= worst(row, side)) row.push(c);
      else { place(row); row = [c]; }
    });
    if (row.length) place(row);
  }

  /* The inside of a frame, where its tiles go. */
  const inner = r => ({ x: r.x + PAD + 1, y: r.y + PAD + HEAD, w: Math.max(0, r.w - 2 * PAD - 2),
    h: Math.max(0, r.h - 2 * PAD - HEAD - 1) });
  /* Lay out the frames so that the tiles, not the frames, are proportional to theorem counts: each
     frame's weight includes its heading and padding, converted to theorems, found by a few passes. */
  function layoutGroups(groups, W, H, T) {
    groups.forEach(g => { g.v = g.total; g.over = 0; });
    for (let pass = 0; pass < 8; pass++) {
      squarify(groups, 0, 0, W, H);
      groups.forEach(g => { const i = inner(g.r); g.over = g.r.w * g.r.h - i.w * i.h; });
      const over = groups.reduce((a, g) => a + g.over, 0);
      const k = Math.max(1e-6, (W * H - over) / T);
      groups.forEach(g => { g.v = g.total + g.over / k; });
    }
    squarify(groups, 0, 0, W, H);
  }

  /* Contrast between two colors, to pick tile text in ink or in the surface color. */
  function rgb(c) {
    c = String(c).trim();
    let m = c.match(/^#([0-9a-f]{6})$/i);
    if (m) return [0, 2, 4].map(i => parseInt(m[1].slice(i, i + 2), 16));
    m = c.match(/^#([0-9a-f]{3})$/i);
    if (m) return [0, 1, 2].map(i => parseInt(m[1][i] + m[1][i], 16));
    m = c.match(/rgba?\(([^)]+)\)/);
    if (m) return m[1].split(/[ ,/]+/).slice(0, 3).map(Number);
    return [128, 128, 128];
  }
  function lum(c) {
    return rgb(c).map(v => { v /= 255; return v <= 0.03928 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4); })
      .reduce((a, v, i) => a + v * [0.2126, 0.7152, 0.0722][i], 0);
  }
  const contrast = (a, b) => { const p = lum(a), q = lum(b); return (Math.max(p, q) + 0.05) / (Math.min(p, q) + 0.05); };
  const stepOf = t => Math.max(0, Math.min(K.RAMP.length - 1, Math.round(t * (K.RAMP.length - 1))));

  function tipModule(m, model, fill) {
    const titles = m.boxes.map(id => (model.byId[id] || {}).t || id);
    const shown = titles.slice(0, 8);
    return `<b>${K.esc(m.name)}</b><div class="k" style="margin:.15rem 0 .35rem">${K.esc(m.group.label)}</div>` +
      K.tipRow('Theorems', num(m.theorems)) +
      `<div class="row"><span class="k"><i class="sw" style="background:${fill}"></i>Reached by a proof on the map</span>` +
      `<span>${num(m.used)} (${pct(m.used, m.theorems)})</span></div>` +
      K.tipRow('Lines', num(m.lines)) +
      K.tipRow('Definitions', num(m.defs)) +
      (titles.length
        ? `<div class="k" style="margin-top:.35rem">${titles.length === 1 ? 'Cited by one box' : 'Cited by ' + titles.length + ' boxes'}</div>` +
          `<div>${shown.map(K.esc).join('; ')}${titles.length > shown.length ? '; and ' + (titles.length - shown.length) + ' more' : ''}</div>`
        : '<div class="k" style="margin-top:.35rem">No box on the map cites this module.</div>');
  }
  function tipGroup(g) {
    return `<b>${K.esc(g.label)}</b>` +
      K.tipRow('Modules', g.mods.length) + K.tipRow('Theorems', num(g.total)) +
      K.tipRow('Reached by a proof on the map', num(g.used) + ' (' + pct(g.used, g.total) + ')');
  }

  function render(el, ctx) {
    const model = ctx.model, S = summary(ctx);
    if (!S || !S.total) {
      el.append(K.el('p', { class: 'empty', text: 'The Lean library has not been counted yet: run map/tools/status.js to fill in the modules.' }));
      return null;
    }
    const W = Math.max(280, Math.floor(ctx.width || 900));
    const narrow = W < 560;
    const H = narrow ? Math.round(Math.min(1000, W * 2.3)) : Math.round(Math.min(680, Math.max(440, W * 0.56)));

    /* legend: the ramp, and what the whole adds up to */
    const leg = K.rampLegend('0%', '100%');
    leg.prepend(K.el('span', { text: 'Share of a module\'s theorems that a proof on the map reaches' }));
    el.append(leg);

    layoutGroups(S.groups, W, H, S.total);
    S.groups.forEach(g => {
      const i = inner(g.r);
      g.mods.forEach(m => { m.v = m.theorems; });
      squarify(g.mods, i.x, i.y, i.w, i.h);
    });

    const ink = K.css('--ink'), surface = K.css('--surface');
    const nameFont = '600 12px ' + K.css('--font-display'), countFont = '11px ' + K.css('--font-display');
    const headFont = '600 12px ' + K.css('--font-display');
    const s = K.svg('svg', { width: W, height: H, viewBox: `0 0 ${W} ${H}`, role: 'img',
      'aria-label': `Treemap of ${S.mods.length} Lean modules holding ${S.total} theorems, grouped by part of the map and colored by the share of theorems a proof on the map reaches.` });

    S.groups.forEach(g => {
      const r = g.r;
      if (r.w <= 0 || r.h <= 0) return;
      const fx = r.x + PAD - 1, fy = r.y + PAD - 1, fw = Math.max(0, r.w - 2 * PAD + 2), fh = Math.max(0, r.h - 2 * PAD + 2);
      const frame = K.svg('g', { class: 'frame' });
      frame.append(K.svg('rect', { x: fx + 0.5, y: fy + 0.5, width: Math.max(0, fw - 1), height: Math.max(0, fh - 1), rx: 6,
        fill: 'none', stroke: K.css('--rule'), 'stroke-width': 1 }));
      /* heading: the part and its total, shortened to fit, else the total alone */
      const room = fw - 12, tot = ', ' + num(g.total);
      const text = [g.short + tot, (TINY[g.key] || g.short) + tot, num(g.total)]
        .find(t => K.measure(t, headFont) <= room) || null;
      const head = K.svg('rect', { class: 'hit', x: fx + 1, y: fy + 1, width: Math.max(0, fw - 2), height: HEAD - 2, rx: 5,
        tabindex: 0, 'aria-label': g.label + ': ' + g.mods.length + ' modules, ' + g.total + ' theorems' });
      frame.append(head);
      if (text) frame.append(K.svg('text', { class: 'strong', x: fx + 7, y: fy + 15, style: 'font-size:12px;pointer-events:none', text }));
      K.hover(head, () => tipGroup(g));
      s.append(frame);

      g.mods.forEach(m => {
        const t = m.r;
        const x = t.x + GAP / 2, y = t.y + GAP / 2, w = t.w - GAP, h = t.h - GAP;
        if (w <= 0.5 || h <= 0.5) return;
        const fill = K.ramp(m.share);
        const textColor = contrast(fill, ink) >= contrast(fill, surface) ? 'var(--ink)' : 'var(--surface)';
        const tile = K.svg('g', { class: 'tile', tabindex: 0, role: 'img', style: 'cursor:default;outline:none',
          'aria-label': `${m.name}: ${m.theorems} theorems, ${pct(m.used, m.theorems)} reached by a proof on the map` });
        const rect = K.svg('rect', { x, y, width: w, height: h, rx: Math.min(4, w / 2, h / 2), fill });
        tile.append(rect);
        /* label: name and count on two lines, or the name alone, only when it fits */
        const pad = 6;
        const small = '600 11px ' + K.css('--font-display');
        const nameSize = K.measure(m.name, nameFont) + 2 * pad <= w ? 12 : K.measure(m.name, small) + 2 * pad - 2 <= w ? 11 : 0;
        const countLong = num(m.theorems) + ' theorems', countShort = num(m.theorems);
        const lbl = [];
        if (nameSize && h >= 38) {
          lbl.push([m.name, 'font-weight:600;font-size:' + nameSize + 'px', 17]);
          const cl = K.measure(countLong, countFont) + 2 * pad <= w ? countLong
            : K.measure(countShort, countFont) + 2 * pad <= w ? countShort : null;
          if (cl) lbl.push([cl, 'font-size:11px', 31]);
        } else if (nameSize && h >= 22) lbl.push([m.name, 'font-weight:600;font-size:' + nameSize + 'px', h / 2 + 4]);
        lbl.forEach(([txt, st, dy]) => tile.append(K.svg('text', { x: x + pad, y: y + dy,
          style: `${st};fill:${textColor};pointer-events:none;font-variant-numeric:tabular-nums`, text: txt })));
        const on = () => { rect.setAttribute('stroke', ink); rect.setAttribute('stroke-width', 2); };
        const off = () => { rect.removeAttribute('stroke'); rect.removeAttribute('stroke-width'); };
        K.hover(tile, () => tipModule(m, model, fill), on, off);
        s.append(tile);
      });
    });
    el.append(s);

    /* table view: every module, in the order of the frames */
    const rows = [];
    const order = {}; model.PARTS.forEach((p, i) => { order[p.key] = i; }); order[SUPPORT.key] = model.PARTS.length;
    S.groups.slice().sort((a, b) => order[a.key] - order[b.key]).forEach(g => g.mods.forEach(m => rows.push({
      module: m.name, part: g.label, theorems: m.theorems, used: m.used, share: m.theorems ? m.used / m.theorems : null,
      lines: m.lines, defs: m.defs, boxIds: m.boxes,
      boxes: m.boxes.map(id => (model.byId[id] || {}).t || id).join('; ') || 'none'
    })));
    const columns = [
      { key: 'module', label: 'Module' },
      { key: 'part', label: 'Part of the map' },
      { key: 'theorems', label: 'Theorems', num: true, fmt: num },
      { key: 'used', label: 'Reached by a proof on the map', num: true, fmt: num },
      { key: 'share', label: 'Share reached', num: true, fmt: v => v == null ? '' : Math.round(100 * v) + '%' },
      { key: 'lines', label: 'Lines', num: true, fmt: num },
      { key: 'defs', label: 'Definitions', num: true, fmt: num },
      { key: 'boxes', label: 'Boxes citing it',
        links: r => r.boxIds.map(id => ({ href: K.mapLink(id), text: (model.byId[id] || {}).t || id })) }
    ];
    return { columns, rows };
  }

  StatusPage.add({
    id: 'library',
    order: 70,
    short: 'Lean library',
    title(ctx) {
      const S = summary(ctx);
      if (!S || !S.total) return 'Where the Lean library is';
      return `Proofs on the map reach ${pct(S.used, S.total)} of the ${num(S.total)} theorems in the Lean library`;
    },
    lede(ctx) {
      const S = summary(ctx);
      if (!S || !S.total) return 'Each rectangle is a module of the Lean library, sized by its number of theorems.';
      const big = S.big, low = S.low;
      return `Each rectangle is one of the ${S.mods.length} Lean modules, sized by its number of theorems and framed by ` +
        `the part of the map whose boxes cite it; the largest frame is ${K.esc(SPOKEN[big.key] || big.label)}, with ` +
        `${num(big.total)} theorems. Color shows how much of a module some box's proof uses: tiles at the low end of the ` +
        `scale, such as ${K.esc(low.name)} at ${pct(low.used, low.theorems)}, hold helper results that no proof on the map reaches yet.`;
    },
    how: 'Counted from the Lean source by map/tools/status.js. A module belongs to the part of the map that most of the boxes ' +
      'citing it belong to, with ties going to the earlier part in reading order; a module that no box cites goes to the ' +
      'supporting library. A theorem counts as reached when the compiled Lean proof of some box on the map uses it, directly ' +
      'or through other theorems. The rectangles follow the squarified treemap method, so each area is proportional to the ' +
      'theorem count, and the frames are sized to leave room for their headings without shrinking the tiles inside. ' +
      'The theorems here come from the index of compiled declarations, so their total can differ by a few from the count ' +
      'of theorem lines in the source given in the tiles at the top of the page.',
    render
  });
})();
