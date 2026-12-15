/* The unlock ranking: every gap (a box that is assumed, cited or open, or an arrow Lean does not check)
   ranked by how many results rest on it, with what settling that one gap alone would free. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const TOP = 20;
  const state = { all: false, last: null };

  /* The ranked debts with the numbers this chart needs. */
  function rank(model) {
    return model.debts.map(d => ({
      d,
      blocks: d.blocks.length,
      whole: d.type === 'arrow' ? null : (d.freesWhole || []).length,
      frees: d.frees.length,
      /* the box a reader lands on: the box itself, or the arrow's target */
      target: d.type === 'arrow' ? d.edge.to : d.id
    })).sort((p, q) => q.blocks - p.blocks || (q.whole || 0) - (p.whole || 0) || q.frees - p.frees ||
      p.d.label.localeCompare(q.d.label));
  }
  const typeLabel = d => d.type === 'arrow'
    ? 'Arrow, ' + ((window.MapModel.LINK_KINDS[d.sub] || {}).label || 'no Lean proof').replace(/^./, c => c.toLowerCase())
    : (window.MapModel.DEBT_TYPES.find(t => t.key === d.type) || {}).label;
  /* An arrow is named by the two boxes it joins. */
  function nameHtml(r, model) {
    const d = r.d;
    if (d.type !== 'arrow') return `<a href="${K.mapLink(d.id)}">${K.esc(d.label)}</a>`;
    const from = (model.byId[d.edge.from] || {}).t, to = (model.byId[d.edge.to] || {}).t;
    return `the arrow from <a href="${K.mapLink(d.edge.from)}">${K.esc(from)}</a> to <a href="${K.mapLink(d.edge.to)}">${K.esc(to)}</a>`;
  }
  function summary(model) {
    const rows = rank(model), n = model.results.length;
    if (!rows.length) return null;
    const top = rows[0];
    const maxFrees = Math.max(...rows.map(r => r.frees));
    const maxWhole = Math.max(...rows.map(r => r.whole || 0));
    const none = rows.filter(r => !r.frees).length;
    return { rows, n, top, maxFrees, maxWhole, none };
  }

  function tipHtml(r, n) {
    const d = r.d, cat = K.debtCat(d.type);
    return `<b>${K.esc(d.label)}</b><div class="k" style="margin:.15rem 0 .35rem">${K.esc(typeLabel(d))}</div>` +
      K.tipRow('Results resting on it', r.blocks + ' of ' + n, cat) +
      K.tipRow('Results whose box would fill if only this were settled', r.whole == null ? 'not a box' : r.whole, 'checked') +
      K.tipRow('Results it frees alone', r.frees, 'axiom') +
      (d.type === 'arrow' ? '<div class="k" style="margin-top:.35rem">The link opens the box the arrow points to.</div>' : '');
  }

  function draw(el, ctx) {
    const K2 = K, model = ctx.model, n = model.results.length;
    const all = rank(model);
    el.textContent = '';
    if (!all.length) {
      el.append(K2.el('p', { class: 'empty', text: 'Every result rests on the axioms through Lean-checked steps: there is no gap left to rank.' }));
      return all;
    }
    const rows = state.all ? all : all.slice(0, TOP);
    const W = Math.max(270, ctx.width || 900);
    const narrow = W < 560;

    const types = model.DEBT_TYPES.filter(t => rows.some(r => r.d.type === t.key));
    el.append(K2.legend(types.map(t => ({ label: t.label, cat: K2.debtCat(t.key) })).concat([
      { label: 'Results whose box would fill if only this gap were settled', cat: 'checked', shape: 'box' },
      { label: 'Results that would then rest on the axioms through Lean alone', cat: 'axiom', shape: 'dot' }])));

    const font = '12px ' + K2.css('--font-display');
    const labelW = narrow ? W : Math.min(320, Math.round(W * 0.32));
    const x0 = narrow ? 7 : labelW + 14, x1 = W - (narrow ? 10 : 24);
    const x = K2.scale(0, n, x0, x1);
    /* names take up to two lines; the second is clipped, and the full name is in the tooltip */
    const textW = (narrow ? x1 - x0 - 10 : labelW) - 4;
    const lines = rows.map(r => twoLines(r.d.label, textW, font));
    const two = lines.some(l => l.length > 1);
    const rowH = narrow ? (two ? 58 : 40) : (two ? 34 : 26), barH = narrow ? 12 : 14;
    const top = 24, plotH = rows.length * rowH;
    const H = top + plotH + 28;
    const s = K2.svg('svg', { width: W, height: H, viewBox: `0 0 ${W} ${H}`, role: 'group',
      'aria-label': `Bar chart of ${rows.length} gaps ranked by the number of results resting on each, out of ${n} results.` });

    /* grid and axis */
    const grid = K2.svg('g', { class: 'grid' });
    const tks = K2.ticks(0, n, narrow ? 5 : 6).filter(v => v < n - (narrow ? 12 : 6));
    tks.forEach(v => {
      grid.append(K2.svg('line', { x1: x(v), x2: x(v), y1: top - 6, y2: top + plotH }));
      s.append(K2.svg('text', { x: x(v), y: 12, 'text-anchor': v === 0 && narrow ? 'start' : 'middle',
        style: 'font-variant-numeric:tabular-nums', text: v }));
    });
    s.append(grid);
    if (!narrow) s.append(K2.svg('text', { x: 0, y: 12, text: state.all ? 'All ' + all.length + ' gaps, most results first' : 'The ' + rows.length + ' gaps with the most results resting on them' }));
    s.append(K2.svg('line', { class: 'axis', x1: x0, x2: x0, y1: top - 6, y2: top + plotH }));

    /* rows */
    const surface = K2.css('--surface');
    rows.forEach((r, i) => {
      const d = r.d, cat = K2.debtCat(d.type), y = top + i * rowH;
      const nl = lines[i].length;
      const by = narrow ? y + rowH - barH - 6 : y + (rowH - barH) / 2, cy = by + barH / 2;
      const g = K2.svg('g', { class: 'row' });
      const hit = K2.svg('rect', { class: 'hit', x: 0, y: y + 1, width: W, height: rowH - 2, rx: 4 });
      g.append(hit);

      const lx = narrow ? x0 : labelW, ly = narrow ? by - 6 - (nl - 1) * 14 : cy + 4 - (nl - 1) * 7;
      const txt = K2.svg('text', { class: 'ink', x: lx, y: ly, 'text-anchor': narrow ? 'start' : 'end', style: 'font-size:12px' },
        lines[i].map((t, j) => K2.svg('tspan', { x: lx, dy: j ? 14 : 0, text: t })));
      const a = K2.svg('a', { href: K2.mapLink(r.target), 'aria-label': d.label + ': ' + r.blocks + ' results rest on it' }, [txt]);
      a.append(K2.svg('title', { text: d.label }));
      g.append(a);

      const xb = x(r.blocks) - x0, xw = r.whole ? x(r.whole) - x0 : 0;
      /* the part that settling this gap alone would fill, from the baseline. Below a box with
         alternatives a gap can free a result that does not rest on it (another route had only
         this gap), so the blue part and the dot may reach past the bar. */
      const full = r.whole && r.whole >= r.blocks;
      if (xw > 0) g.append(K2.svg('path', { d: barPath(x0, by, xw, barH, full ? 4 : 0),
        fill: K2.color('checked') }));
      if (!full && r.blocks > 0) {
        const start = xw > 0 ? xw + 2 : 0;
        if (xb - start > 0.5) g.append(K2.svg('path', { d: barPath(x0 + start, by, xb - start, barH, 4), fill: K2.color(cat) }));
      }
      if (r.frees > 0) g.append(K2.svg('circle', { cx: x(r.frees), cy, r: 4.5, fill: K2.color('axiom'),
        stroke: surface, 'stroke-width': 2 }));
      g.append(K2.svg('text', { x: x(r.blocks) + 6, y: cy + 4, class: i === 0 ? 'strong' : null,
        style: 'font-variant-numeric:tabular-nums', text: r.blocks }));

      K2.hover(g, () => tipHtml(r, n), () => hit.classList.add('on'), () => hit.classList.remove('on'));
      a.addEventListener('focus', e => { K2.tip.show(e, tipHtml(r, n)); hit.classList.add('on'); });
      a.addEventListener('blur', () => { K2.tip.hide(); hit.classList.remove('on'); });
      s.append(g);
    });

    /* reference: every result */
    const rx = x(n), yb = top + plotH;
    s.append(K2.svg('line', { x1: rx, x2: rx, y1: top - 6, y2: yb + 4, stroke: K2.css('--muted'), 'stroke-width': 1.5,
      'stroke-dasharray': '6 4' }));
    s.append(K2.svg('text', { x: rx, y: yb + 18, 'text-anchor': 'end', text: 'All ' + n + ' results' }));
    s.append(K2.svg('text', { x: x0 + (narrow ? 0 : 6), y: yb + 18, text: 'Results resting on the gap' }));
    el.append(s);
    return all;
  }
  function twoLines(text, w, font) {
    const ls = K.wrap(text, w, font);
    if (ls.length <= 2) return ls.map(l => K.clip(l, w, font));
    return [ls[0], K.clip(ls.slice(1).join(' '), w, font)];
  }
  /* A bar from x with a rounded data end of radius rad and a square baseline end. */
  function barPath(x, y, w, h, rad) {
    const r = Math.min(rad, w / 2, h / 2);
    return `M${x},${y}H${x + w - r}` + (r ? `A${r},${r} 0 0 1 ${x + w},${y + r}` : '') +
      `V${y + h - r}` + (r ? `A${r},${r} 0 0 1 ${x + w - r},${y + h}` : '') + `H${x}Z`;
  }

  StatusPage.add({
    id: 'unlock',
    order: 20,
    short: 'Which gap holds back the most',
    title(ctx) {
      const v = summary(ctx.model);
      if (!v) return 'Which gap holds back the most results';
      const most = Math.max(v.maxFrees, v.maxWhole);
      /* Below alternatives one gap can free more results than rest on any single gap. */
      return `${v.top.blocks} of ${v.n} results rest on the same gap` + (most < v.top.blocks
        ? `, yet no single gap frees more than ${most} on its own` : `; settling one gap alone frees up to ${most}`);
    },
    lede(ctx) {
      const v = summary(ctx.model);
      if (!v) return 'Each bar counts the results that rest on its gap. Long bars with little blue show that most results rest on several gaps at once.';
      return `Each bar counts the results that rest on its gap; the blue part and the dot count what settling that gap alone would free. ` +
        `The longest bar is ${nameHtml(v.top, ctx.model)}: ` +
        `${v.top.blocks} of the ${v.n} results rest on it. Yet ${v.none} of the ${v.rows.length} gaps would bring no result down to the axioms by themselves, ` +
        `because most results rest on several gaps at once. It is the combination that matters.`;
    },
    how: 'For each result, the model collects the gaps above it on the map: the boxes that are assumed, cited or open, ' +
      'and the arrows that Lean does not check (two checked boxes with no Lean proof path between them yet, or a step argued only in words). ' +
      'A box marked as having alternatives follows from any one of the boxes above it, so it needs only one route to be clear. ' +
      'A gap’s bar counts the results that rest on it along every route. The blue part, for boxes only, counts the results whose box ' +
      'on the map would fill if this gap alone were settled. The dot counts the results that would then rest on the axioms through ' +
      'Lean-checked steps alone. Without alternatives both are results for which this is the only gap of its kind above them. ' +
      'Below a box with alternatives a gap can also free a result that does not rest on it, when it is the last gap on one route, ' +
      'so the blue part and the dot can reach past the bar. The dashed line marks all results. ' +
      'Names link to the box on the map; an arrow links to the box it points to.',
    render(el, ctx) {
      state.last = { el, ctx };
      let btn = ctx.controls && ctx.controls.querySelector('[data-unlock-all]');
      const total = ctx.model.debts.length;
      if (ctx.controls && !btn && total > TOP) {
        btn = K.el('button', { class: 'btn', type: 'button', 'data-unlock-all': '', 'aria-pressed': 'false' });
        btn.addEventListener('click', () => {
          state.all = !state.all;
          btn.setAttribute('aria-pressed', String(state.all));
          btn.textContent = state.all ? 'Show top ' + TOP : 'Show all ' + total;
          K.tip.hide();
          draw(state.last.el, state.last.ctx);
        });
        ctx.controls.prepend(btn);
      }
      if (btn) btn.textContent = state.all ? 'Show top ' + TOP : 'Show all ' + total;
      const all = draw(el, ctx);
      return {
        columns: [
          { key: 'label', label: 'Gap', link: r => K.mapLink(r.target) },
          { key: 'type', label: 'Type' },
          { key: 'blocks', label: 'Results resting on it', num: true },
          { key: 'whole', label: 'Boxes it fills alone', num: true, fmt: v => v == null ? 'not a box' : v },
          { key: 'frees', label: 'Results it frees alone', num: true }
        ],
        rows: all.map(r => ({ label: r.d.label, type: typeLabel(r.d), blocks: r.blocks, whole: r.whole, frees: r.frees,
          target: r.target }))
      };
    }
  });
})();
