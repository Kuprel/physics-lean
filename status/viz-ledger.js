/* The assumption ledger: one row per result checked by machine, one column per debt, a mark where the
   result rests on the debt. Rows are grouped by part and sorted by number of debts; columns are grouped
   by type of debt and sorted by how many results rest on each. */
(function () {
  'use strict';
  const K = window.StatusKit;

  const KIND_NOTE = {
    as: 'An assumed box: taken as given, not derived',
    ci: 'A cited box: a result taken from the literature',
    op: 'An open box: a question nobody has settled',
    missing: 'An arrow between two checked boxes with no Lean proof path yet',
    context: 'An arrow argued in words only, not checked by Lean',
    unknown: 'An arrow the Lean index does not cover'
  };

  /* A path for a bar that hangs down from a baseline at y0: square at the top, rounded at the end. */
  function hangingBar(x, y0, w, len, r) {
    r = Math.min(r, w / 2, len);
    return `M${x},${y0}h${w}v${len - r}a${r},${r} 0 0 1 ${-r},${r}h${-(w - 2 * r)}a${r},${r} 0 0 1 ${-r},${-r}z`;
  }

  function render(el, ctx) {
    const m = ctx.model, info = m.info;
    const font = '11px ' + K.css('--font-display');
    const fontBold = '600 11px ' + K.css('--font-display');
    const typeLabel = {}; m.DEBT_TYPES.forEach(t => { typeLabel[t.key] = t.label; });
    const partLabel = {}; m.PARTS.forEach(p => { partLabel[p.key] = p.label; });

    if (!m.results.length) {
      el.append(K.el('p', { class: 'empty', text: 'There are no checked results on the map yet.' }));
      return null;
    }

    /* Columns: the debts, already sorted by type and then by how many results rest on each. A debt no
       result rests on, on any route, would be an empty column, so it gets none: open boxes sit at the
       ends of the map, and a cited box can have no result below it. A box group then names its share
       of the map's boxes of that kind, so its count reads against the map's legend. */
    const onSome = new Set();
    m.results.forEach(n => (info[n.id].someRoutes || []).forEach(d => onSome.add(d.key)));
    const kindOf = { as: 'as', ci: 'ci', op: 'op' };
    const groups = m.DEBT_TYPES.map(t => {
      const cols = m.debts.filter(d => d.type === t.key && (d.blocks.length || onSome.has(d.key)));
      const all = kindOf[t.key] ? m.nodes.filter(n => n.k === kindOf[t.key]).length : cols.length;
      return { type: t.key, label: t.label, cols, all };
    }).filter(g => g.cols.length);
    const cols = [].concat(...groups.map(g => g.cols));
    const colIndex = new Map(cols.map((d, i) => [d.key, i]));

    /* Rows: the results, grouped by part in reading order, fewest debts first, then in map order. */
    const order = new Map(m.nodes.map((n, i) => [n.id, i]));
    const parts = m.PARTS.map(p => ({ key: p.key, label: p.label,
      rows: m.results.filter(n => info[n.id].part === p.key)
        .sort((a, b) => info[b.id].strict - info[a.id].strict || info[a.id].debts.length - info[b.id].debts.length ||
          order.get(a.id) - order.get(b.id)) }))
      .filter(p => p.rows.length);

    /* Sizes. The matrix fits the card when it can; on a phone it scrolls sideways under sticky row labels. */
    const W = ctx.width || 900, narrow = W < 640;
    const GAP = 10, COUNT_W = 38, nGaps = groups.length - 1;
    const colP = Math.max(12, Math.min(15, Math.floor((W - (narrow ? 136 : 220) - COUNT_W - GAP * nGaps) / cols.length)));
    const rowP = narrow ? 18 : 16;
    const labelW = narrow ? 136 : Math.max(220, Math.min(480, W - COUNT_W - GAP * nGaps - cols.length * colP - 2));
    const HEAD = narrow ? 170 : 190, TOP = HEAD + 6, BAND = 28, MARGIN = 48;

    const colX = []; let x = 2;
    groups.forEach((g, gi) => { if (gi) x += GAP; g.x0 = x; g.cols.forEach(() => { colX.push(x); x += colP; }); g.x1 = x; });
    const matW = x, countX = matW + COUNT_W - 4, rightW = matW + COUNT_W;

    const rows = []; let y = TOP;
    parts.forEach((p, pi) => {
      p.y = y; y += BAND;
      p.rows.forEach(n => {
        rows.push({ n, y, part: p, debts: info[n.id].debts, some: info[n.id].someRoutes, done: info[n.id].strict });
        y += rowP;
      });
      if (pi < parts.length - 1) y += 6;
    });
    const matBottom = y + 6, H = matBottom + MARGIN + 8;

    /* Two SVGs side by side: the row labels stay put while the matrix scrolls on a narrow screen. */
    const left = K.svg('svg', { width: labelW, height: H, role: 'group', 'aria-label': 'Results checked by machine, grouped by part, each a link to its box on the map', style: 'overflow:visible' });
    const right = K.svg('svg', { width: rightW, height: H, role: 'group',
      'aria-label': `A matrix of ${rows.length} results against ${cols.length} things they still rest on` });
    const wrap = K.el('div', { style: 'display:flex;width:max-content;min-width:100%' }, [
      K.el('div', { style: `position:sticky;left:0;z-index:1;background:var(--surface);flex:0 0 ${labelW}px` }, [left]),
      K.el('div', { style: 'flex:0 0 auto' }, [right])]);

    /* Legend: the type of each column, and the shading of a row with nothing left to settle. */
    /* A box group's share is always in the legend too, since its header may have room only for the count. */
    const legend = K.legend(groups.map(g => ({ cat: K.debtCat(g.type), label: g.all > g.cols.length
      ? `${g.label}: ${g.cols.length} of the map's ${g.all} have a result resting on them` : g.label })).concat([
      { label: 'Result with no gap on some route: every step on it is checked in Lean', color: K.color('checked'), fillColor: K.wash('checked') }]));
    /* The legend stays in view while the matrix scrolls sideways. */
    legend.style.cssText = `position:sticky;left:0;max-width:${Math.max(200, W)}px`;
    el.append(legend, wrap);

    /* Hover layers, under everything else. */
    const hov = 'fill:var(--hover);display:none';
    const rowBandL = K.svg('rect', { x: 0, width: labelW, height: rowP, style: hov });
    const rowBandR = K.svg('rect', { x: 0, width: rightW, height: rowP, style: hov });
    const colBand = K.svg('rect', { y: 22, width: colP, height: matBottom + MARGIN - 22, style: hov });
    left.append(rowBandL); right.append(rowBandR, colBand);

    /* Column group headers: the type in words, with a rule in its color beneath. */
    groups.forEach(g => {
      const n = g.cols.length, w = g.x1 - g.x0;
      const full = g.label + ' (' + n + (g.all > n ? ' of ' + g.all : '') + ')';
      /* A narrow group drops the share first (the hover title keeps it), then clips the name, never the count. */
      const fits = t => K.measure(t, fontBold) <= w, short = g.label + ' (' + n + ')';
      const count = ' (' + n + ')', room = w - K.measure(count, fontBold);
      const text = fits(full) ? full : fits(short) ? short
        : room >= 24 ? K.clip(g.label, room, fontBold) + count : K.clip(String(n), w, fontBold);
      const head = K.svg('text', { x: g.x0, y: 12, class: 'strong', text });
      if (text !== full) head.append(K.svg('title', { text: full }));
      right.append(head);
      right.append(K.svg('rect', { x: g.x0 + 1, y: 17, width: g.x1 - g.x0 - 2, height: 3, rx: 1.5, fill: K.color(K.debtCat(g.type)) }));
    });

    /* Column labels, rotated, each a link to its box on the map (an arrow links to the box it points into). */
    const labH = HEAD - 34;
    function debtName(d, w) {
      if (d.type !== 'arrow') return K.clip(d.label, w, font);
      const a = (m.byId[d.edge.from] || {}).t || d.edge.from, b = (m.byId[d.edge.to] || {}).t || d.edge.to;
      const full = a + ' → ' + b;
      if (K.measure(full, font) <= w) return full;
      const arrW = K.measure(' → ', font), half = (w - arrW) / 2;
      const aw = Math.min(K.measure(a, font), half);
      return K.clip(a, aw, font) + ' → ' + K.clip(b, w - arrW - aw, font);
    }
    function debtTip(d) {
      const cat = K.debtCat(d.type);
      let head;
      if (d.type === 'arrow') {
        const a = m.byId[d.edge.from] || {}, b = m.byId[d.edge.to] || {};
        head = `<b>${K.esc(a.t || d.edge.from)}</b> → <b>${K.esc(b.t || d.edge.to)}</b>`;
      } else head = `<b>${K.esc(d.label)}</b>`;
      return head + `<div class="k" style="margin:.2rem 0 .35rem">${K.esc(KIND_NOTE[d.type === 'arrow' ? d.sub : d.type] || '')}</div>` +
        K.tipRow('Type', typeLabel[d.type], cat) +
        K.tipRow('Results resting on it', d.blocks.length) +
        (d.frees.length ? K.tipRow('Results settling it alone would free', d.frees.length) : '');
    }
    const colText = [];
    cols.forEach((d, i) => {
      const cx = colX[i] + colP / 2;
      const t = K.svg('text', { x: cx + 3.5, y: HEAD - 4, transform: `rotate(-90 ${cx + 3.5} ${HEAD - 4})`, text: debtName(d, labH) });
      colText.push(t);
      const link = K.svg('a', { href: K.mapLink(d.type === 'arrow' ? d.edge.to : d.id), 'aria-label': d.label }, [
        K.svg('rect', { x: colX[i], y: 24, width: colP, height: HEAD - 24, fill: 'transparent' }), t]);
      K.hover(link, () => debtTip(d), () => setHover(null, i), () => setHover(null, null));
      right.append(link);
    });
    right.append(K.svg('text', { x: countX, y: HEAD - 4, 'text-anchor': 'end', text: 'Gaps' }));
    left.append(K.svg('text', { x: 0, y: HEAD - 4, text: 'Result' }));

    /* Part bands. */
    parts.forEach((p, pi) => {
      if (pi) {
        left.append(K.svg('line', { class: 'grid', x1: 0, x2: labelW, y1: p.y - 3, y2: p.y - 3 }));
        right.append(K.svg('line', { class: 'grid', x1: 0, x2: rightW, y1: p.y - 3, y2: p.y - 3 }));
      }
      const count = K.plural(p.rows.length, 'result', 'results');
      const room = labelW - K.measure(count, '12px ' + K.css('--font-display')) - 14;
      const fontTitle = '700 12px ' + K.css('--font-display');
      const label = K.measure(p.label, fontTitle) <= room ? p.label : p.label.split(':')[0];
      const t = K.svg('text', { x: 0, y: p.y + 18, class: 'title' }, [
        K.svg('tspan', { text: K.clip(label, room, fontTitle) }),
        K.svg('tspan', { dx: 8, style: 'font-weight:400;fill:var(--muted)', text: count })]);
      left.append(t);
    });

    /* Rows with nothing left to settle read as complete: a wash across the matrix, with a note on the first. */
    parts.forEach(p => {
      const done = rows.filter(r => r.part === p && r.done);
      if (!done.length) return;
      const y0 = done[0].y, h = done.length * rowP;
      right.append(K.svg('rect', { x: 0, y: y0 + 1, width: matW, height: h - 2, rx: 3, fill: K.wash('checked') }));
      const note = done.some(r => r.some.length)
        ? 'Nothing left to settle: each of these has a route on which every box and arrow is checked in Lean'
        : 'Nothing left to settle: every box and arrow above ' + (done.length === 1 ? 'it' : 'these') + ' is checked in Lean';
      right.append(K.svg('text', { x: 6, y: y0 + rowP / 2 + 4, class: 'ink', text: K.clip(note, matW - 12, font) }));
    });

    /* Cells. */
    const cellG = K.svg('g', {});
    rows.forEach(r => {
      r.set = new Set();
      r.debts.forEach(d => {
        const i = colIndex.get(d.key);
        if (i == null) return;
        r.set.add(i);
        cellG.append(K.svg('rect', { x: colX[i] + 1, y: r.y + 1, width: colP - 2, height: rowP - 2, rx: 2,
          fill: K.color(K.debtCat(d.type)) }));
      });
      /* below a box with alternatives: a gap on some routes but not all, drawn as a pale cell */
      r.someSet = new Set();
      r.some.forEach(d => {
        const i = colIndex.get(d.key);
        if (i == null) return;
        r.someSet.add(i);
        cellG.append(K.svg('rect', { x: colX[i] + 1, y: r.y + 1, width: colP - 2, height: rowP - 2, rx: 2,
          fill: K.wash(K.debtCat(d.type)), stroke: K.color(K.debtCat(d.type)), 'stroke-width': 0.75 }));
      });
    });
    right.append(cellG);

    /* Row labels (links to the map) and the count of debts at the right. */
    const rowText = [];
    rows.forEach((r, j) => {
      const t = K.svg('text', { x: 0, y: r.y + rowP / 2 + 4, class: 'ink', text: K.clip(r.n.t, labelW - 10, font) });
      rowText.push(t);
      const a = K.svg('a', { href: K.mapLink(r.n.id), 'aria-label': r.n.t + ', ' + K.plural(r.debts.length, 'gap', 'gaps') }, [
        K.svg('rect', { x: 0, y: r.y, width: labelW, height: rowP, fill: 'transparent' }), t]);
      K.hover(a, () => rowTip(r), () => setHover(j, null), () => setHover(null, null));
      left.append(a);
      right.append(K.svg('text', { x: countX, y: r.y + rowP / 2 + 4, 'text-anchor': 'end',
        style: 'font-variant-numeric:tabular-nums', class: r.debts.length ? null : 'ink', text: r.debts.length }));
    });
    function rowTip(r) {
      const by = {}; r.debts.forEach(d => { by[d.type] = (by[d.type] || 0) + 1; });
      return `<b>${K.esc(r.n.t)}</b><div class="k" style="margin:.2rem 0 .35rem">${K.esc(r.part.label)}</div>` +
        (r.debts.length ? groups.filter(g => by[g.type]).map(g => K.tipRow(g.label, by[g.type], K.debtCat(g.type))).join('') +
          K.tipRow('All gaps', r.debts.length) + (r.some.length ? K.tipRow('More on some routes only', r.some.length) : '')
          : r.done ? (r.some.length
            ? '<div>One route has no gaps beyond the stated axioms and setting.</div>' +
              K.tipRow('Gaps on other routes', r.some.length)
            : '<div>No separate gaps on this route. Check the theorem for conditions stated inside the box.</div>')
          : K.tipRow('Gaps on some routes only', r.some.length));
    }

    /* Bottom margin: how many results rest on each debt, as short bars hanging from a baseline. */
    const maxB = Math.max(1, ...cols.map(d => d.blocks.length)), b0 = matBottom + 2, barMax = MARGIN - 14;
    right.append(K.svg('line', { class: 'axis', x1: 0, x2: matW, y1: b0, y2: b0 }));
    left.append(K.svg('text', { x: labelW - 8, y: b0 + 12, 'text-anchor': 'end', text: narrow ? 'Results resting on it' : 'Results resting on each column' }));
    groups.forEach(g => {
      const top = g.cols.reduce((a, d) => (d.blocks.length > a.blocks.length ? d : a), g.cols[0]);
      if (!top.blocks.length) {
        right.append(K.svg('text', { x: (g.x0 + g.x1) / 2, y: b0 + 14, 'text-anchor': 'middle', text: 'none' }));
        return;
      }
      g.cols.forEach(d => {
        const i = colIndex.get(d.key), n = d.blocks.length;
        if (!n) return;
        const len = Math.max(2, n / maxB * barMax);
        const bar = K.svg('path', { d: hangingBar(colX[i] + 1, b0 + 1, colP - 2, len, 4), fill: K.color(K.debtCat(d.type)) });
        const hit = K.svg('rect', { x: colX[i], y: b0, width: colP, height: MARGIN, fill: 'transparent' });
        const gEl = K.svg('g', { tabindex: 0, 'aria-label': d.label + ': ' + K.plural(n, 'result rests', 'results rest') + ' on it' }, [bar, hit]);
        K.hover(gEl, () => debtTip(d), () => setHover(null, i), () => setHover(null, null));
        right.append(gEl);
        /* the number stays inside the matrix even under the first column */
        const nx = Math.max(colX[i] + colP / 2, K.measure(String(n), font) / 2 + 1);
        if (d === top) right.append(K.svg('text', { x: nx, y: b0 + len + 13, 'text-anchor': 'middle',
          style: 'font-variant-numeric:tabular-nums', text: n }));
      });
    });

    /* The crosshair: one hit layer over the cells finds the row and column under the pointer. */
    const hit = K.svg('rect', { x: 0, y: TOP, width: matW, height: matBottom - TOP, fill: 'transparent' });
    right.append(hit);
    function find(e) {
      const r = right.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
      const i = colX.findIndex(cx => px >= cx && px < cx + colP);
      const j = rows.findIndex(rw => py >= rw.y && py < rw.y + rowP);
      return { i: i < 0 ? null : i, j: j < 0 ? null : j };
    }
    function cellTip(i, j) {
      const r = rows[j], d = cols[i], on = r.set.has(i);
      const name = d.type === 'arrow' ? debtName(d, 1e9) : d.label;
      const how = on ? 'rests on' : r.someSet.has(i) ? 'rests on, on some routes only,' : 'does not rest on';
      return `<b>${K.esc(r.n.t)}</b><div class="k" style="margin:.2rem 0 .35rem">${how}</div>` +
        `<b>${K.esc(name)}</b><div class="k" style="margin:.2rem 0 .35rem">${K.esc(KIND_NOTE[d.type === 'arrow' ? d.sub : d.type] || '')}</div>` +
        K.tipRow('Type', typeLabel[d.type], K.debtCat(d.type)) +
        K.tipRow('Gaps on every route above this result', r.debts.length) +
        K.tipRow('Results resting on this', d.blocks.length);
    }
    let cur = '';
    hit.addEventListener('mousemove', e => {
      const { i, j } = find(e);
      if (i == null || j == null) { cur = ''; K.tip.hide(); setHover(null, null); return; }
      const key = i + ',' + j;
      if (key !== cur) { cur = key; K.tip.show(e, cellTip(i, j)); setHover(j, i); }
      else K.tip.move(e);
    });
    hit.addEventListener('mouseleave', () => { cur = ''; K.tip.hide(); setHover(null, null); });
    hit.addEventListener('click', e => {
      const { j } = find(e);
      if (j != null) location.href = K.mapLink(rows[j].n.id);
    });
    hit.style.cursor = 'pointer';

    let lastRow = null, lastCol = null;
    function setHover(j, i) {
      if (lastRow != null) rowText[lastRow].setAttribute('class', 'ink');
      if (lastCol != null) colText[lastCol].removeAttribute('class');
      lastRow = j; lastCol = i;
      if (j != null) {
        const yy = rows[j].y;
        rowBandL.setAttribute('y', yy); rowBandR.setAttribute('y', yy);
        rowBandL.style.display = rowBandR.style.display = '';
        rowText[j].setAttribute('class', 'strong');
      } else rowBandL.style.display = rowBandR.style.display = 'none';
      if (i != null) {
        colBand.setAttribute('x', colX[i]); colBand.style.display = '';
        colText[i].setAttribute('class', 'strong');
      } else colBand.style.display = 'none';
    }

    /* Table view: one row per result, in the order of the chart. */
    const fullName = d => d.type === 'arrow' ? debtName(d, 1e9) : d.label;
    return {
      columns: [
        { key: 'title', label: 'Result', link: r => K.mapLink(r.id) },
        { key: 'part', label: 'Part' },
        { key: 'n', label: 'Gaps', num: true },
        { key: 'list', label: 'What it still rests on', links: r => r.links }
      ],
      rows: rows.map(r => ({
        id: r.n.id, title: r.n.t, part: r.part.label.replace(/ \(.*\)$/, ''), n: r.debts.length,
        list: r.debts.length ? groups.map(g => {
          const ds = r.debts.filter(d => d.type === g.type).sort((p, q) => colIndex.get(p.key) - colIndex.get(q.key));
          return ds.length ? g.label + ': ' + ds.map(fullName).join('; ') + '.' : '';
        }).filter(Boolean).join(' ') : !r.done
          ? 'No single gap: every route above it has one, but none lies on all of them (' + r.some.length + ' on some routes).'
          : r.some.length ? 'Nothing on one route: every box and arrow on it is checked in Lean (' + r.some.length +
            ' gaps lie on other routes).' : 'Nothing: every box and arrow above it is checked in Lean.',
        links: [].concat(...groups.map(g => {
          const ds = r.debts.filter(d => d.type === g.type).sort((p, q) => colIndex.get(p.key) - colIndex.get(q.key));
          if (!ds.length) return [];
          return [' ' + g.label + ': '].concat(ds.map(d => ({ href: K.mapLink(d.type === 'arrow' ? d.edge.to : d.id),
            text: fullName(d) })), ['.']);
        })).map((x, i) => (i === 0 && typeof x === 'string' ? x.trimStart() : x))
      }))
    };
  }

  StatusPage.add({
    id: 'ledger', order: 10, short: 'What each result rests on',
    /* A checkable title, from the counts now. */
    title(ctx) {
      const m = ctx.model, n = m.results.length;
      const open = m.results.filter(r => !m.info[r.id].strict);
      if (!n || !open.length) return 'What each result still rests on';
      /* A result below alternatives can need no single gap and still not be clear: every route has
         some gap, but no gap is on all of them. Such results are counted apart, not as zero. */
      const ds = open.map(r => m.info[r.id].debts.length).filter(k => k > 0), split = open.length - ds.length;
      const head = `${n - open.length} of the ${n} results have a route with no gap`;
      const rest = ds.length ? `${split ? '; ' + ds.length + ' others' : '; the others'} rest on ` +
        (Math.min(...ds) === Math.max(...ds) ? ds[0] : `${Math.min(...ds)} to ${Math.max(...ds)}`) + ' each' : '';
      const alt = split ? `; ${split} more have a gap on every route but none shared by all` : '';
      return head + rest + alt;
    },
    lede: 'Each row shows a result checked in Lean. Columns count separate assumptions, citations and unverified links on the map. ' +
      'Shaded rows have a route with no such gaps. Individual theorems may still have conditions. The quantum setting includes keeping selected outcomes ' +
      'and running a device beside an idle bit. Click a row to see its precise hypotheses.',
    how: 'A result rests on a gap when the gap lies on a path of arrows above it on the map. A box marked as ' +
      'having alternatives follows from any one of the boxes above it, so there a gap counts only when every ' +
      'route has it; a gap on some routes only is drawn as a pale cell. A gap is a box ' +
      'that is assumed, cited or open, or an arrow that Lean does not check: an arrow between two checked boxes ' +
      'with no Lean proof path, or one argued only in words. Rows are grouped by part and sorted by their number ' +
      'of gaps, fewest first; columns are grouped by type and sorted by how many results rest on each, shown by ' +
      'the bars along the bottom. Only a gap that some result rests on gets a column, so where a group gives two ' +
      'numbers, in the legend and in its header when there is room, the first counts the boxes of that kind that ' +
      'hold a result back and the second all such boxes on the map. Open boxes sit at the ends of the map, so no result rests on them and they get no column. ' +
      'Hover a cell ' +
      'for the pair, or click a row to open its box on the map.',
    render
  });
})();
