/* The ledger tracks outstanding inputs separately from links between theorems. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const KIND_NOTE = {
    as: 'An additional input to the derivation.',
    ci: 'The literature supplies the full claim. Lean checks the specific results listed on the map.',
    op: 'An open research problem.',
    cited: 'A citation supplies this link.',
    open: 'This link involves an open research problem.',
    missing: 'No Lean proof path connects these results.',
    context: 'The argument for this link is given in words.',
    unmatched: 'The index could not match this input to a Lean statement.',
    unknown: 'The Lean index does not cover this link.'
  };

  // Keep the controls and focus when redrawing the chart or its table.
  const controls = new WeakMap();
  function filters(el, ctx, groups) {
    if (controls.has(el)) return controls.get(el);
    const slugs = { as: 'assumptions', ci: 'cited', op: 'open', arrow: 'links' };
    const initial = new URLSearchParams(location.search).get('columns');
    const state = { type: groups.find(g => slugs[g.type] === initial)?.type || '', query: '' };
    const tabs = K.el('div', { class: 'ledger-filters', role: 'group', 'aria-label': 'Show columns' });
    for (const g of [{ type: '', label: 'All columns' }, ...groups]) {
      const button = K.el('button', { class: 'btn', type: 'button', 'data-group': g.type,
        'aria-pressed': String(state.type === g.type) }, [g.label, g.cols ? K.el('b', { text: g.cols.length }) : null]);
      if (g.type) button.style.setProperty('--mark', 'var(' + K.CATS[K.debtCat(g.type)].color + ')');
      button.addEventListener('click', () => {
        for (const b of tabs.children) b.setAttribute('aria-pressed', String(b === button));
        state.type = g.type;
        ctx.redraw();
        const url = new URL(location.href);
        if (state.type) url.searchParams.set('columns', slugs[state.type]);
        else url.searchParams.delete('columns');
        if (url.protocol !== 'file:') history.replaceState(history.state, '', url);
      });
      tabs.append(button);
    }
    const input = K.el('input', { type: 'search', placeholder: 'Find a column or MapID',
      'aria-label': 'Search column names, link endpoints and MapIDs' });
    input.addEventListener('input', () => {
      state.query = input.value.toLowerCase().trim();
      ctx.redraw();
    });
    state.jump = K.el('select', { class: 'ledger-jump btn', 'aria-label': 'Jump to a group of results' });
    state.summary = K.el('span', { role: 'status', class: 'ledger-count' });
    el.before(K.el('div', { class: 'ledger-toolbar' }, [tabs, state.jump, input]), state.summary);
    controls.set(el, state);
    return state;
  }

  function proofLabel(n, info) {
    if (info.proofStatus === 'standard') return 'Math';
    if (info.proofStatus === 'strict') return 'Physics';
    if (info.grayInputs?.length) return 'Gray result upstream';
    if (!info.hasFoundation && n.k === 'pr') return 'No indexed axiom path';
    return 'Conditional';
  }

  // With no outstanding input columns the ledger still has a row for
  // each result. Read the named sources from its compiled proof paths.
  function proofList(el, m, entries) {
    const rows = [];
    for (const part of m.PARTS) {
      const members = entries.filter(r => m.info[r.n.id].part === part.key);
      if (!members.length) continue;
      const count = kind => members.filter(r => m.info[r.n.id].proofStatus === kind).length;
      const breakdown = [ ['standard', 'math'], ['strict', 'physics'], ['pr', 'gray'] ]
        .filter(([kind]) => count(kind)).map(([kind, label]) => count(kind) + ' ' + label).join(' · ');
      const section = K.el('details', { class: 'proof-group', open: rows.length ? null : '' }, [
        K.el('summary', {}, [part.label, K.el('span', { text: breakdown })])
      ]);
      for (const { n } of members) {
        const info = m.info[n.id];
        const link = id => ({ href: K.mapLink(id), text: m.byId[id].code });
        const inputs = [...info.leanAxioms, ...info.constants].map(link), others = (n.unnamed?.laws || []).map(link);
        const proof = proofLabel(n, info);
        const label = inputs.map(a => a.text).join(', ') +
          (others.length ? ' · under other names ' + others.map(a => a.text).join(', ') : '');
        section.append(K.el('a', { class: 'proof-row', href: K.mapLink(n.id), 'data-proof': info.proofStatus }, [
          K.el('span', { text: n.t }), K.el('span', { text: info.proofStatus === 'strict' ? label : proof })
        ]));
        rows.push({ id: n.id, title: n.t, part: part.label, inputs, others, proof });
      }
      el.append(section);
    }
    return {
      columns: [
        { key: 'title', label: 'Map box', link: r => K.mapLink(r.id) },
        { key: 'part', label: 'Group' },
        { key: 'proof', label: 'Proof status' },
        { key: 'inputs', label: 'Axioms reached in Lean', links: r => r.inputs },
        { key: 'others', label: 'Under another name', links: r => r.others }
      ],
      rows
    };
  }

  function render(el, ctx) {
    const m = ctx.model, info = m.info;
    const font = '11px ' + K.css('--font-display');
    const fontBold = '600 11px ' + K.css('--font-display');
    const typeLabel = { as: 'Assumptions', ci: 'Cited results', op: 'Open inputs', arrow: 'Unproven links' };
    const { columns, rows: entries } = m.ledger({ listedOnly: true });
    const total = new Map(), active = new Set();
    for (const row of entries) {
      for (const d of row.marks) {
        active.add(d);
        total.set(d, (total.get(d) || 0) + 1);
      }
      for (const d of row.some) active.add(d);
    }
    const count = d => total.get(d) || 0;
    const rank = new Map(ctx.status.assumptionIds.map((id, index) => [id, index]));
    const allGroups = m.DEBT_TYPES.map(({ key }) => ({
      type: key, label: typeLabel[key], cols: columns.filter(d => d.type === key && active.has(d))
        .sort((a, b) => count(b) - count(a) || (key === 'as' ? rank.get(a.id) - rank.get(b.id) : 0))
    })).filter(g => g.cols.length);
    if (!allGroups.length) return proofList(el, m, entries);
    const state = filters(el, ctx, allGroups);
    const name = id => m.byId[id].n || id;
    const shortName = d => d.edge ? name(d.edge.from) + ' → ' + name(d.edge.to) : name(d.id);
    const queryId = window.MapIds.searchLink(state.query);
    const matches = d => [d.label, shortName(d), d.key, d.sub].join(' ').toLowerCase().includes(state.query) ||
      (d.edge ? d.edge.key : d.id) === queryId || d.edge?.from === queryId || d.edge?.to === queryId;
    const groups = allGroups.filter(g => !state.type || g.type === state.type)
      .map(g => ({ ...g, cols: g.cols.filter(matches) })).filter(g => g.cols.length);
    const cols = groups.flatMap(g => g.cols);
    const colIndex = new Map(cols.map((d, i) => [d.key, i]));
    const visible = d => colIndex.has(d.key);
    const filtered = state.type || state.query;
    const selected = entries.filter(r => !filtered || r.marks.some(visible) || r.some.some(visible));
    state.jump.hidden = true;
    state.summary.textContent = filtered && cols.length ? K.plural(cols.length, 'column', 'columns') +
      ' · ' + K.plural(selected.length, 'matching row', 'matching rows') : '';
    if (!cols.length) {
      state.summary.textContent = filtered ? 'No matching columns. Try another name or clear the search.' :
        'There are no separate inputs or unproven links to display.';
      return null;
    }

    // Follow the derivation in reading order, including parts proved in full.
    // Only the extra destinations belong outside the sections of Lean results.
    const parts = [
      ...m.PARTS.map(p => ({ label: p.label, rows: selected.filter(r =>
        r.n.k === 'pr' && info[r.n.id].part === p.key) })),
      { label: 'Cited results', rows: selected.filter(r => r.n.k === 'ci') },
      { label: 'Open problems', rows: selected.filter(r => r.n.k === 'op') },
      { label: 'Other inputs', rows: selected.filter(r => !['pr', 'ci', 'op'].includes(r.n.k)) }
    ].filter(p => p.rows.length);
    const empty = r => !r.marks.length && !r.some.length;
    const status = r => info[r.n.id].proofStatus;
    const priority = r => status(r) === 'standard' ? 2 : status(r) === 'strict' ? 1 : 0;
    for (const p of parts) p.rows.sort((a, b) => priority(b) - priority(a) || empty(b) - empty(a) ||
      a.marks.filter(visible).length - b.marks.filter(visible).length);
    /* Fit the whole matrix to the card and let the page handle vertical scrolling. */
    const W = ctx.width || 900, narrow = W < 640;
    const GAP = 10, COUNT_W = 42, nGaps = groups.length - 1;
    const baseWidth = narrow ? Math.min(150, Math.round(W * .44)) : 204;
    const colP = Math.max(12, Math.min(21, Math.floor((W - baseWidth - COUNT_W - GAP * nGaps - 3) / cols.length)));
    const rowP = narrow ? 23 : 20;
    const labelW = narrow ? baseWidth : Math.max(baseWidth, Math.min(420, W - COUNT_W - GAP * nGaps - cols.length * colP - 3));
    const HEAD = Math.ceil(Math.max(115, ...cols.map(d => K.measure(shortName(d), font)))) + 37;
    const TOP = 0, BAND = 29, MARGIN = 48;

    const colX = []; let x = 2;
    groups.forEach((g, gi) => { if (gi) x += GAP; g.x0 = x; g.cols.forEach(() => { colX.push(x); x += colP; }); g.x1 = x; });
    const matW = x, countX = matW + COUNT_W - 4, rightW = matW + COUNT_W;

    const rows = []; let y = TOP;
    parts.forEach((p, pi) => {
      p.y = y; y += BAND;
      p.rows.forEach(r => {
        rows.push({ ...r, y, part: p, marks: r.marks.filter(visible), some: r.some.filter(visible) });
        y += rowP;
      });
      if (pi < parts.length - 1) y += 6;
    });
    const matBottom = y + 6, H = matBottom + MARGIN + 8;

    // One drawing keeps the headings, theorem rows and totals together in the page flow.
    const width = labelW + rightW, height = HEAD + H;
    const figure = K.svg('svg', { width, height, viewBox: `0 0 ${width} ${height}`,
      tabindex: -1, role: 'group', 'aria-label': 'Proof dependencies' });
    const group = (x, y, label) => K.svg('g', { transform: `translate(${x} ${y})`, role: 'group', 'aria-label': label });
    const corner = group(0, 0, 'Evidence for all links on the map');
    const headers = group(labelW, 0, 'Column names, each linking to its destination on the map');
    const left = group(0, HEAD, 'Row names, each linking to its box on the map');
    const right = group(labelW, HEAD, 'Dependencies for ' + rows.length + ' rows and ' + cols.length + ' columns');
    figure.append(corner, headers, left, right,
      K.svg('line', { class: 'grid', x1: labelW, x2: labelW, y1: 0, y2: height }),
      K.svg('line', { class: 'axis', x1: 0, x2: width, y1: HEAD, y2: HEAD }));
    el.append(figure);
    // A complete subject can occupy several screens before the first marked cell.
    if (parts.length > 1) {
      state.jump.hidden = false;
      state.jump.replaceChildren(new Option('Jump to group…', ''),
        ...parts.map(p => new Option(p.label, String(p.y))));
      state.jump.onchange = () => {
        const point = new DOMPoint(0, Number(state.jump.value)).matrixTransform(left.getScreenCTM());
        window.scrollBy(0, point.y - document.getElementById('toc').offsetHeight);
        state.jump.selectedIndex = 0;
        figure.focus({ preventScroll: true });
      };
    }
    const kinds = m.counts.byKind;
    const unknown = m.unproven.filter(e => !['cited', 'open'].includes(e.kind)).length;
    const counts = [
      ...(kinds.logical ? [['Lean foundation links', kinds.logical]] : []),
      ['Proof paths', kinds.proof || 0],
      ['Matched premises', kinds.premise || 0],
      ...(kinds.cited ? [['Cited links', kinds.cited]] : []),
      ...(kinds.open ? [['Open links', kinds.open]] : []),
      ...(unknown ? [['Other gaps', unknown]] : []),
      ['Unproven links', m.unproven.length]
    ];
    corner.append(K.svg('text', { x: 0, y: 12, class: 'strong', text: 'All map links' }),
      K.svg('text', { x: labelW - 12, y: 12, 'text-anchor': 'end', class: 'strong', text: m.edges.length }));
    counts.forEach(([label, n], i) => {
      const y = 36 + i * 18;
      corner.append(K.svg('text', { x: 0, y, text: K.clip(label, labelW - 38, font) }),
        K.svg('text', { x: labelW - 12, y, 'text-anchor': 'end', class: 'ink', text: n }));
    });
    corner.append(K.svg('text', { x: 0, y: HEAD - 6, class: 'strong', text: 'Map box' }));

    const hov = 'fill:var(--hover);display:none';
    const rowBandL = K.svg('rect', { x: 0, width: labelW, height: rowP, style: hov });
    const rowBandR = K.svg('rect', { x: 0, width: rightW, height: rowP, style: hov });
    const colBand = K.svg('rect', { y: 0, width: colP, height: matBottom + MARGIN, style: hov });
    left.append(rowBandL); right.append(rowBandR, colBand);

    groups.forEach(g => {
      const w = g.x1 - g.x0;
      const full = g.label + ' (' + g.cols.length + ')';
      const small = { as: 'Assumed', ci: 'Cited', op: 'Open', arrow: 'Links' }[g.type];
      const header = K.svg('text', { x: g.x0, y: 12, class: 'strong',
        text: K.measure(full, fontBold) <= w ? full : K.measure(small, fontBold) <= w ? small : g.cols.length });
      header.append(K.svg('title', { text: full }));
      headers.append(header, K.svg('rect', { x: g.x0 + 1, y: 17, width: w - 2, height: 3, rx: 1.5,
        fill: K.color(K.debtCat(g.type)) }));
    });

    function note(d) { return KIND_NOTE[d.sub || d.type] || KIND_NOTE.unknown; }
    function columnTitle(d) {
      return d.edge ? K.mapTitle(d.label, d.edge.from, d.edge.to) : K.mapTitle(d.label, d.id);
    }
    function debtTip(d) {
      return columnTitle(d) + '<div class="k" style="margin:.2rem 0 .35rem">' + K.esc(note(d)) +
        '</div>' + K.tipRow('Rows requiring this', count(d), K.debtCat(d.type)) +
        (d.blocks ? K.tipRow('Lean results requiring this', d.blocks.length) : '') +
        (d.frees?.length ? K.tipRow('Results settling it alone would free', d.frees.length) : '');
    }
    const colText = [];
    cols.forEach((d, i) => {
      const x = colX[i] + colP / 2 + 3.5, y = HEAD - 6;
      const t = K.svg('text', { x, y, transform: 'rotate(-90 ' + x + ' ' + y + ')', text: shortName(d) });
      colText.push(t);
      const link = K.svg('a', { href: K.mapLink(d.edge ? d.edge.to : d.id),
        'data-column': d.key, 'data-kind': d.sub || d.type, 'aria-label': d.label + '. ' + note(d) }, [
        K.svg('rect', { x: colX[i], y: 24, width: colP, height: HEAD - 24, fill: 'transparent' }), t]);
      K.hover(link, () => debtTip(d), () => setHover(null, i), () => setHover(null, null));
      headers.append(link);
    });
    headers.append(K.svg('text', { x: countX, y: HEAD - 6, 'text-anchor': 'end', text: 'Total' }));

    /* Part bands. */
    parts.forEach((p, pi) => {
      if (pi) {
        left.append(K.svg('line', { class: 'grid', x1: 0, x2: labelW, y1: p.y - 3, y2: p.y - 3 }));
        right.append(K.svg('line', { class: 'grid', x1: 0, x2: rightW, y1: p.y - 3, y2: p.y - 3 }));
      }
      const count = String(p.rows.length);
      const room = labelW - K.measure(count, '12px ' + K.css('--font-display')) - 14;
      const fontTitle = '700 12px ' + K.css('--font-display');
      const short = p.label.split(':').pop().replace(/ \(.*$/, '').trim();
      const label = K.measure(p.label, fontTitle) <= room ? p.label : short[0].toUpperCase() + short.slice(1);
      const t = K.svg('text', { x: 0, y: p.y + 18, class: 'title' }, [
        K.svg('tspan', { text: K.clip(label, room, fontTitle) }),
        K.svg('tspan', { dx: 8, style: 'font-weight:400;fill:var(--muted)', text: count })]);
      left.append(t);
    });

    // A zero in the input columns alone does not establish a proof from the axioms.
    function band(group, fill, label) {
      if (!group.length) return;
      const y0 = group[0].y, h = group.length * rowP;
      right.append(K.svg('rect', { x: 0, y: y0 + 1, width: matW, height: h - 2, rx: 3, fill }));
      right.append(K.svg('text', { x: 6, y: y0 + rowP / 2 + 4, class: 'ink',
        text: K.clip(label, matW - 12, font) }));
    }
    parts.forEach(p => {
      const proofs = rows.filter(r => r.part === p && r.n.k === 'pr');
      band(proofs.filter(r => status(r) === 'standard'), 'var(--proved-wash)', 'Standard Lean only');
      band(proofs.filter(r => status(r) === 'strict'), 'var(--c-checked-wash)', 'Uses physical inputs');
      band(proofs.filter(r => status(r) === 'pr' && empty(r)), 'var(--other-wash)', 'No visible inputs');
    });

    /* Cells. */
    const cellG = K.svg('g', {});
    rows.forEach(r => {
      r.set = new Set();
      r.marks.forEach(d => {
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

    /* Row totals count the required marks in the currently visible columns. */
    const rowText = [];
    rows.forEach((r, j) => {
      const title = narrow && r.n.n && K.measure(r.n.t, font) > labelW - 10 ? r.n.n : r.n.t;
      const t = K.svg('text', { x: 0, y: r.y + rowP / 2 + 4, class: 'ink', text: K.clip(title, labelW - 10, font) });
      rowText.push(t);
      const a = K.svg('a', { href: K.mapLink(r.n.id), 'aria-label': r.n.t + ', ' + K.plural(r.marks.length, 'required column', 'required columns') }, [
        K.svg('rect', { x: 0, y: r.y, width: labelW, height: rowP, fill: 'transparent' }), t]);
      K.hover(a, () => rowTip(r), () => setHover(j, null), () => setHover(null, null));
      left.append(a);
      right.append(K.svg('text', { x: countX, y: r.y + rowP / 2 + 4, 'text-anchor': 'end',
        style: 'font-variant-numeric:tabular-nums', class: r.marks.length ? null : 'ink', text: r.marks.length }));
    });
    function rowTip(r) {
      const by = {}; r.marks.forEach(d => { by[d.type] = (by[d.type] || 0) + 1; });
      return K.mapTitle(r.n.t, r.n.id) + `<div class="k" style="margin:.2rem 0 .35rem">${K.esc(r.part.label)}</div>` +
        (r.marks.length ? groups.filter(g => by[g.type]).map(g => K.tipRow(g.label, by[g.type], K.debtCat(g.type))).join('') +
          K.tipRow('Required columns', r.marks.length) + (r.some.length ? K.tipRow('More on some routes only', r.some.length) : '')
          : status(r) === 'standard' ? '<div>Standard Lean only. No numbered physics axiom, experimental condition or physical constant.</div>'
          : status(r) === 'strict' ? K.tipRow('Lean proof inputs', [...info[r.n.id].leanAxioms, ...info[r.n.id].constants]
            .map(id => id.split('-')[0].toUpperCase()).join(', ')) +
            (r.n.unnamed ? K.tipRow('Under other names', r.n.unnamed.laws.map(id => id.toUpperCase()).join(', ')) : '')
          : info[r.n.id].grayInputs?.length ? K.tipRow('Gray results upstream', info[r.n.id].grayInputs.length)
          : r.some.length ? K.tipRow('Some routes only', r.some.length)
          : r.n.k === 'ci' ? '<div>The full result relies on a citation.</div>'
          : '<div>No required inputs in the visible columns. Select the row to see the full dependencies on the map.</div>');
    }

    /* The footer counts all rows, including the separate cited and open groups. */
    const maxB = Math.max(1, ...cols.map(count)), b0 = matBottom + 2, barMax = MARGIN - 14;
    right.append(K.svg('line', { class: 'axis', x1: 0, x2: matW, y1: b0, y2: b0 }));
    left.append(K.svg('text', { x: labelW - 8, y: b0 + 12, 'text-anchor': 'end', text: 'Rows per column' }));
    groups.forEach(g => {
      const top = g.cols.reduce((a, d) => (count(d) > count(a) ? d : a), g.cols[0]);
      if (!count(top)) {
        right.append(K.svg('text', { x: (g.x0 + g.x1) / 2, y: b0 + 14, 'text-anchor': 'middle', text: 'none' }));
        return;
      }
      g.cols.forEach(d => {
        const i = colIndex.get(d.key), n = count(d);
        if (!n) return;
        const len = Math.max(2, n / maxB * barMax);
        const bar = K.svg('rect', { x: colX[i] + 1, y: b0 + 1, width: colP - 2, height: len, rx: 2, fill: K.color(K.debtCat(d.type)) });
        const hit = K.svg('rect', { x: colX[i], y: b0, width: colP, height: MARGIN, fill: 'transparent' });
        const gEl = K.svg('g', { tabindex: 0, 'aria-label': d.label + ': ' + K.plural(n, 'row depends', 'rows depend') + ' on it' }, [bar, hit]);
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
      const { x: px, y: py } = new DOMPoint(e.clientX, e.clientY).matrixTransform(right.getScreenCTM().inverse());
      const i = colX.findIndex(cx => px >= cx && px < cx + colP);
      const j = rows.findIndex(rw => py >= rw.y && py < rw.y + rowP);
      return { i: i < 0 ? null : i, j: j < 0 ? null : j };
    }
    function cellTip(i, j) {
      const r = rows[j], d = cols[i], on = r.set.has(i);
      const how = on ? 'rests on' : r.someSet.has(i) ? 'rests on, on some routes only,' : 'does not rest on';
      return K.mapTitle(r.n.t, r.n.id) + `<div class="k" style="margin:.2rem 0 .35rem">${how}</div>` +
        columnTitle(d) + `<div class="k" style="margin:.2rem 0 .35rem">${K.esc(note(d))}</div>` +
        K.tipRow('Type', typeLabel[d.type], K.debtCat(d.type)) +
        K.tipRow('Required columns for this row', r.marks.length) +
        K.tipRow('Rows requiring this', count(d));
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

    // The accessible view keeps every selected column, with both link endpoints.
    function names(list) {
      const refs = [];
      for (const d of list.slice().sort((a, b) => colIndex.get(a.key) - colIndex.get(b.key))) {
        if (refs.length) refs.push(' · ');
        if (d.edge) {
          refs.push({ href: K.mapLink(d.edge.from), text: m.byId[d.edge.from].t }, ' → ',
            { href: K.mapLink(d.edge.to), text: m.byId[d.edge.to].t },
            ' (' + (m.LINK_KINDS[d.sub] || m.LINK_KINDS.unknown).label + ')');
        } else refs.push({ href: K.mapLink(d.id), text: d.label });
      }
      return refs;
    }
    return {
      columns: [
        { key: 'title', label: 'Map box', link: r => K.mapLink(r.id) },
        { key: 'part', label: 'Group' },
        { key: 'proof', label: 'Proof status' },
        { key: 'n', label: 'Total', num: true },
        { key: 'boxes', label: 'Inputs', links: r => r.boxes },
        ...(groups.some(g => g.type === 'arrow') ? [{ key: 'links', label: 'Unproven links', links: r => r.links }] : []),
        { key: 'some', label: 'Some routes only', links: r => r.some }
      ],
      rows: rows.map(r => ({
        id: r.n.id, title: r.n.t, part: r.part.label, n: r.marks.length,
        proof: r.n.k === 'pr' ? proofLabel(r.n, info[r.n.id]) : r.part.label,
        boxes: names(r.marks.filter(d => !d.edge)), links: names(r.marks.filter(d => d.edge)), some: names(r.some)
      }))
    };
  }

  StatusPage.add({
    id: 'ledger', order: 10, short: 'What each result rests on',
    title({ model: m }) {
      return m.counts.standard + ' results use only standard Lean axioms and ' + m.counts.numbered + ' also use physical laws or constants';
    },
    lede({ model: m }) {
      const { proof = 0, premise = 0, logical = 0, numerical = 0 } = m.counts.byKind;
      const remaining = m.unproven.length;
      const summary = remaining
        ? K.plural(remaining, 'link still needs', 'links still need') + ' verification. '
        : 'All ' + m.edges.length + ' map links are checked. ';
      if (!m.ledger({ listedOnly: true }).columns.length)
        return summary + K.plural(logical, 'link starts', 'links start') + ' at the Lean foundation, ' +
          proof + ' connect Lean theorems, ' + premise + ' trace physical axioms and ' + numerical + ' trace constants. ' +
          'Open a group to see each result’s status. Select a result to inspect its hypotheses on the map.';
      const count = m.ledger({ listedOnly: true }).columns.filter(d => d.type === 'as').length;
      return 'The columns show ' + K.plural(count, 'distinct assumption', 'distinct assumptions') +
        ' from <a href="../#proofs/assumptions">TODO</a>. The assumptions required by the most results come first. Select a row to see all its inputs on the map. ' +
        summary + K.plural(proof, 'proof path connects', 'proof paths connect') + ' Lean theorems and ' +
        K.plural(premise, 'link matches', 'links match') + ' a premise in a Lean statement.';
    },
    how: 'The green results use only the three standard Lean axioms and refer to no physics axiom, experimental condition ' +
      'or physical constant. The blue results require physical laws or constants. The audit finds these by name in both ' +
      'statements and proofs, including definitions. Some results also assume laws under other names, for example inside a ' +
      'laboratory record. Results that refer to an experimental condition by name stay outside the map.',
    render
  });
})();
