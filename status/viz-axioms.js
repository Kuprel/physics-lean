/* The axiom usage grid: for each result, which of the setting and the nine axioms its compiled Lean
   proof reaches (filled dot), and which sit above it only on the map (ring). */
(function () {
  'use strict';
  const K = window.StatusKit;

  /* Short part names for narrow label columns: the words before a colon or a bracket. */
  const shortPart = label => label.split(/[:(]/)[0].trim();
  const stepNum = s => { const m = String(s || '').match(/(\d+)/); return m ? +m[1] : 99; };
  const list = ids => ids.length ? ids.join(', ') : 'none';

  StatusPage.add({
    id: 'axioms',
    order: 30,
    short: 'Axioms used',
    /* A checkable title, from the counts now. */
    title(ctx) {
      const m = ctx.model, n = m.results.length;
      const ax = new Set(m.nodes.filter(b => b.k === 'ax' || b.k === 'setting').map(b => b.id));
      const lean = m.results.filter(r => m.info[r.id].leanAxioms.length).length;
      const map = m.results.filter(r => !m.info[r.id].leanAxioms.length && [...m.info[r.id].ancestors].some(a => ax.has(a))).length;
      if (!n) return 'Which axioms each result uses, in Lean and on the map';
      return `${lean} of the ${n} results reach an axiom in Lean; ${map} more have one above them only on the map`;
    },
    lede: 'Each row is a result checked by machine; each column is the setting or one of the nine axioms. ' +
      'A filled dot means the Lean proof of the result reaches the axiom’s own Lean statement; a ring ' +
      'means only the map draws the axiom above it. Look for the filled dots: they are the results whose Lean ' +
      'proof starts from the axioms themselves. A ring marks a Lean proof that takes what it needs as ' +
      'hypotheses instead.',
    how: 'A dot: following the compiled Lean proofs of a box’s theorems through every theorem and ' +
      'definition they use reaches the Lean statement of the axiom. A ring: the axiom is an ancestor of ' +
      'the box along the map’s arrows, and no Lean path reaches it. The setting counts as reached through ' +
      'its own Lean theorems. S2, S3 and S4 have no Lean statement yet, so those three columns can show ' +
      'only rings. Totals count results, not dots.',
    render(el, ctx) {
      const m = ctx.model, info = m.info;
      const cols = m.nodes.filter(n => n.k === 'setting').concat(m.axioms).map(n => {
        const isSetting = n.k === 'setting';
        const label = isSetting ? 'Setting' : (n.t.match(/^([A-Z]\d+)/) || [, n.id])[1];
        const name = isSetting ? (n.s || 'Before the axioms') : n.t.replace(/^[A-Z]\d+\.\s*/, '');
        /* Only an axiom with a Lean statement can be reached by a Lean proof (see map/tools/status.js). */
        const traced = (n.lean || []).length > 0;
        return { id: n.id, node: n, label, name, isSetting, traced, lean: 0, map: 0 };
      });
      if (!m.results.length || !cols.length) {
        el.append(K.el('p', { class: 'empty', text: 'No results or axioms are on the map yet.' }));
        return null;
      }

      /* Rows: results grouped by part in reading order, by step inside a part. */
      const groups = [];
      m.PARTS.forEach(p => {
        const rows = m.results.map((n, i) => ({ n, i })).filter(r => info[r.n.id].part === p.key)
          .sort((a, b) => stepNum(a.n.s) - stepNum(b.n.s) || a.i - b.i).map(r => r.n);
        if (rows.length) groups.push({ part: p, rows });
      });
      const cell = (n, c) => {
        const i = info[n.id], lean = i.leanAxioms.includes(c.id), map = i.ancestors.has(c.id);
        return { lean, map, state: lean ? 'lean' : map ? 'map' : 'none' };
      };
      const rowInfo = {};
      let rings = 0;
      m.results.forEach(n => {
        const inLean = [], mapOnly = [];
        cols.forEach(c => {
          const s = cell(n, c);
          if (s.lean) { inLean.push(c.label); c.lean++; }
          else if (s.map) mapOnly.push(c.label);
          if (s.map) c.map++;
          if (s.state === 'map') rings++;
        });
        rowInfo[n.id] = { inLean, mapOnly };
      });
      const dots = cols.reduce((s, c) => s + c.lean, 0);

      /* Legend for the two shapes, and a key to the column labels. */
      el.append(K.legend([
        { label: 'The Lean proof reaches the axiom', cat: 'checked', shape: 'dot', count: dots },
        { label: 'Above the result on the map only', color: K.css('--muted'), shape: 'ring', count: rings }
      ]));
      const key = K.el('div', { class: 'legend', 'aria-label': 'Column key' });
      cols.forEach(c => key.append(K.el('span', { class: 'item' }, [K.el('a', { href: K.mapLink(c.id),
        html: `<b>${K.esc(c.label)}</b> ${K.esc(c.isSetting ? 'what comes ' + c.name.toLowerCase() : c.name)}` +
          (!c.traced ? ' <span>(rings only)</span>' : '') })])));
      el.append(key);

      /* Geometry. */
      const W = ctx.width, narrow = W < 720;
      const fontRow = (narrow ? '11px ' : '12px ') + K.css('--font-display'), fontHead = '600 11px ' + K.css('--font-display');
      const longest = Math.max(...m.results.map(n => K.measure(n.t, fontRow)));
      const colW = narrow ? Math.min(34, Math.max(18, Math.floor((W - 184) / 9))) : 44, gapG = narrow ? 4 : 10;
      const widths = cols.map(c => c.isSetting ? Math.max(colW, Math.ceil(K.measure(c.label, fontHead)) + 10) : colW);
      const gridW = widths.reduce((a, b) => a + b, 0) + 2 * gapG + 4;
      const labelW = narrow ? Math.max(104, Math.min(220, W - gridW - 2)) : Math.max(220, Math.min(Math.ceil(longest) + 20, W - gridW - 4, 520));
      const xs = [];
      let x = 2;
      cols.forEach((c, j) => {
        if (j > 0 && (c.isSetting !== cols[j - 1].isSetting || c.label[0] !== cols[j - 1].label[0])) x += gapG;
        xs.push(x); x += widths[j];
      });
      const headH = 30, totH = 20, groupH = 30, rowH = 18, footH = 28;
      const layout = [];
      let y = headH + 2 * totH + 6;
      groups.forEach(g => {
        layout.push({ type: 'group', g, y }); y += groupH;
        g.rows.forEach(n => { layout.push({ type: 'row', n, g, y }); y += rowH; });
      });
      const gridTop = headH + 2 * totH + 6, gridBottom = y;
      const H = y + footH;

      const wrapper = K.el('div', { style: 'display:flex;width:max-content;min-width:100%' });
      const left = K.svg('svg', { width: labelW, height: H, viewBox: `0 0 ${labelW} ${H}`, role: 'group',
        'aria-label': 'Results checked by machine, grouped by part, each a link to its box on the map',
        style: 'position:sticky;left:0;z-index:1;background:var(--surface);flex-shrink:0' });
      const right = K.svg('svg', { width: x + 4, height: H, viewBox: `0 0 ${x + 4} ${H}`, role: 'group',
        'aria-label': `Grid of ${m.results.length} results by ${cols.length} columns: ${dots} filled dots where a ` +
          `Lean proof reaches an axiom and ${rings} rings where only the map does. The table view lists them.` });
      wrapper.append(left, right);
      el.append(wrapper);

      /* Hover bands: one row band in each svg and one column band. */
      const bandL = K.svg('rect', { x: 0, width: labelW, height: rowH, style: 'fill:var(--hover)', visibility: 'hidden' });
      const bandR = K.svg('rect', { x: 0, width: x + 4, height: rowH, style: 'fill:var(--hover)', visibility: 'hidden' });
      const bandC = K.svg('rect', { y: 0, height: H, style: 'fill:var(--hover)', visibility: 'hidden' });
      left.append(bandL); right.append(bandC, bandR);
      const showRow = yy => { [bandL, bandR].forEach(b => { b.setAttribute('y', yy); b.setAttribute('height', rowH); b.setAttribute('visibility', 'visible'); }); };
      const showCol = j => { bandC.setAttribute('x', xs[j]); bandC.setAttribute('width', widths[j]); bandC.setAttribute('visibility', 'visible'); };
      const hide = () => [bandL, bandR, bandC].forEach(b => b.setAttribute('visibility', 'hidden'));

      const colTip = c => {
        const statement = c.traced ? 'Lean statement: ' + c.node.lean.join(', ')
          : 'No Lean statement yet, so no Lean proof can reach it: this column shows rings only.';
        return `<b>${K.esc(c.node.t)}</b><div class="k">${K.esc(statement)}</div>` +
          K.tipRow('Results reaching it in Lean', c.lean, 'checked') +
          K.tipRow('Results with it above on the map', c.map);
      };
      const rowTip = n => {
        const r = rowInfo[n.id];
        return `<b>${K.esc(n.t)}</b><div class="k">${K.esc(n.s || '')}</div>` +
          K.tipRow('Reached in Lean', list(r.inLean), 'checked') + K.tipRow('Only on the map', list(r.mapOnly));
      };

      /* Column headers, top and bottom. */
      [[headH - 10, 'top'], [gridBottom + 18, 'bottom']].forEach(([ty]) => {
        cols.forEach((c, j) => {
          const a = K.svg('a', { href: K.mapLink(c.id), 'aria-label': c.node.t });
          a.append(K.svg('rect', { class: 'hit', x: xs[j], y: ty - 14, width: widths[j], height: 20, rx: 4 }),
            K.svg('text', { x: xs[j] + widths[j] / 2, y: ty, 'text-anchor': 'middle', class: c.traced ? 'strong' : null,
              style: c.traced ? null : 'font-weight:600', text: c.label }));
          K.hover(a, () => colTip(c), () => showCol(j), hide);
          right.append(a);
        });
      });
      left.append(K.svg('text', { x: 0, y: headH - 10, class: 'strong', text: 'Result' }));

      /* Totals: how many results reach each column in Lean, and on the map. */
      [['lean', 'Reached in Lean'], ['map', 'Above on the map']].forEach(([kind, label], t) => {
        const ty = headH + t * totH;
        const mark = kind === 'lean'
          ? K.svg('circle', { cx: 6, cy: ty + 10, r: 4.5, style: 'fill:var(--c-checked)' })
          : K.svg('circle', { cx: 6, cy: ty + 10, r: 4, style: 'fill:none;stroke:var(--muted);stroke-width:1.5' });
        left.append(mark, K.svg('text', { x: 18, y: ty + 14, class: kind === 'lean' ? 'ink' : null,
          text: narrow ? (kind === 'lean' ? 'In Lean' : 'On map') : label + ' (results)' }));
        cols.forEach((c, j) => {
          const g = K.svg('g', {});
          g.append(K.svg('rect', { class: 'hit', x: xs[j], y: ty, width: widths[j], height: totH, rx: 3 }),
            K.svg('text', { x: xs[j] + widths[j] / 2, y: ty + 14, 'text-anchor': 'middle',
              class: kind === 'lean' ? 'strong' : null, style: 'font-variant-numeric:tabular-nums', text: c[kind] }));
          K.hover(g, () => colTip(c), () => showCol(j), hide);
          right.append(g);
        });
      });
      right.append(K.svg('line', { class: 'axis', x1: 0, x2: x + 4, y1: gridTop - 3, y2: gridTop - 3 }));
      left.append(K.svg('line', { class: 'axis', x1: 0, x2: labelW, y1: gridTop - 3, y2: gridTop - 3 }));

      /* Groups and rows. */
      layout.forEach(it => {
        if (it.type === 'group') {
          const lab = it.g.part.label;
          const fit = K.measure(lab, '600 12px ' + K.css('--font-display')) <= labelW - 4 ? lab
            : K.clip(shortPart(lab), labelW - 4, '600 12px ' + K.css('--font-display'));
          if (it !== layout[0]) {
            left.append(K.svg('line', { class: 'grid', x1: 0, x2: labelW, y1: it.y + 4, y2: it.y + 4 }));
            right.append(K.svg('line', { class: 'grid', x1: 0, x2: x + 4, y1: it.y + 4, y2: it.y + 4 }));
          }
          const t = K.svg('text', { x: 0, y: it.y + 22, class: 'title', text: fit });
          const n = it.g.rows.length;
          t.append(K.svg('title', { text: `${lab}: ${K.plural(n, 'result', 'results')}` }));
          left.append(t);
          if (it.g.rows.every(r => cols.every(c => cell(r, c).state === 'none')))
            right.append(K.svg('text', { x: 4, y: it.y + 22, text: narrow ? 'No axiom above these' : 'No axiom is above these results on the map' }));
          return;
        }
        const n = it.n;
        const a = K.svg('a', { href: K.mapLink(n.id), 'aria-label': n.t });
        a.append(K.svg('rect', { x: 0, y: it.y, width: labelW, height: rowH, fill: 'transparent' }),
          K.svg('text', { x: 4, y: it.y + 13, class: 'ink', style: narrow ? null : 'font-size:12px', text: K.clip(n.t, labelW - 10, fontRow) }));
        K.hover(a, () => rowTip(n), () => showRow(it.y), hide);
        left.append(a);
        cols.forEach((c, j) => {
          const s = cell(n, c), cx = xs[j] + widths[j] / 2, cy = it.y + rowH / 2;
          const g = K.svg('g', {});
          g.append(K.svg('rect', { x: xs[j], y: it.y, width: widths[j], height: rowH, fill: 'transparent' }));
          if (s.state === 'lean') g.append(K.svg('circle', { cx, cy, r: 4.5, style: 'fill:var(--c-checked)' }));
          else if (s.state === 'map') g.append(K.svg('circle', { cx, cy, r: 4, style: 'fill:none;stroke:var(--muted);stroke-width:1.5' }));
          const say = s.state === 'lean' ? (s.map ? 'The Lean proof reaches this axiom’s Lean statement.'
              : 'The Lean proof reaches this axiom, though the map draws no path from it.')
            : s.state === 'map' ? (c.traced ? 'Above the result on the map; no Lean proof reaches it yet.'
              : 'Above the result on the map; it has no Lean statement for a proof to reach.')
            : 'Not above this result.';
          K.hover(g, () => `<b>${K.esc(c.node.t)}</b> for <b>${K.esc(n.t)}</b><div class="k">${K.esc(say)}</div>`,
            () => { showRow(it.y); showCol(j); }, hide);
          right.append(g);
        });
      });

      /* Table view: per result, the axioms reached in Lean and those only on the map. */
      const rows = [];
      groups.forEach(g => g.rows.forEach(n => rows.push({ id: n.id, title: n.t, step: n.s || '',
        part: shortPart(g.part.label), lean: list(rowInfo[n.id].inLean), map: list(rowInfo[n.id].mapOnly),
        nLean: rowInfo[n.id].inLean.length, nMap: rowInfo[n.id].mapOnly.length })));
      return {
        columns: [
          { key: 'title', label: 'Result', link: r => K.mapLink(r.id) },
          { key: 'step', label: 'Step' },
          { key: 'part', label: 'Part' },
          { key: 'lean', label: 'Reached in Lean' },
          { key: 'map', label: 'Only on the map' },
          { key: 'nLean', label: 'In Lean', num: true },
          { key: 'nMap', label: 'Map only', num: true }
        ],
        rows
      };
    }
  });
})();
