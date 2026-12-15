/* The flow of arrows: an alluvial diagram of every arrow on the map, followed from the kind of box it
   leaves, through how it is justified, to the part of the derivation it enters. Each band is one
   (from kind, justification, to part) triple; its width is the number of arrows. Bands are colored
   by the justification, so the blue share is the share a machine has checked. */
(function () {
  'use strict';
  const K = window.StatusKit;

  /* Left column: the kind of box an arrow leaves. */
  const FROM = [
    { key: 'ax', label: 'Axiom or setting', kinds: ['ax', 'setting'], tip: 'the setting or one of the nine axioms' },
    { key: 'pr', label: 'Checked result', kinds: ['pr'], tip: 'a result checked by machine' },
    { key: 'as', label: 'Assumed box', kinds: ['as'], tip: 'a box taken as given' },
    { key: 'ci', label: 'Cited box', kinds: ['ci'], tip: 'a result taken from the literature' },
    { key: 'op', label: 'Open box', kinds: ['op'], tip: 'an open question' }
  ];
  /* Middle column: how the arrow is justified. a is the band's opacity over the surface, validated
     as composited colors in both modes; premise is the lighter checked treatment. */
  const HOW = [
    { key: 'proof', cat: 'checked', a: 0.75, note: 'a proof path in the compiled Lean proofs' },
    { key: 'premise', cat: 'checked', a: 0.35, note: 'the map records the source box as an input' },
    { key: 'cited', cat: 'cited', a: 0.75, note: 'the arrow leaves or enters a cited box' },
    { key: 'open', cat: 'open', a: 0.65, note: 'the arrow leaves or enters an open box' },
    { key: 'missing', cat: 'arrow', a: 0.75, note: 'two checked boxes with no Lean proof path between them yet' },
    { key: 'context', cat: 'arrow', a: 0.25, hatch: true, note: 'a dependency argued in words only' },
    { key: 'unknown', cat: 'arrow', a: 0.25, hatch: true, note: 'an arrow the Lean index does not list' }
  ];
  /* Right column: the part of the derivation the arrow enters. Short names for narrow screens. */
  const SHORT = { one: ['Part one: quantum theory', 'Part one'], two: ['Part two: particles, forces, gravity', 'Part two'],
    edge: ['The edge: horizons, area bound', 'The edge'], ads: ['Anti-de Sitter space', 'Anti-de Sitter'],
    open: ['Open problems', 'Open problems'], axioms: ['Axioms', 'Axioms'] };

  function rgba(hex, a) {
    const h = hex.replace('#', '');
    const f = h.length === 3 ? h.split('').map(c => c + c).join('') : h;
    const n = [0, 2, 4].map(i => parseInt(f.slice(i, i + 2), 16));
    return `rgba(${n[0]},${n[1]},${n[2]},${a})`;
  }

  function render(el, ctx) {
    const m = ctx.model, W = Math.max(270, Math.floor(ctx.width)), narrow = W < 640;
    const kindToFrom = {};
    FROM.forEach((f, i) => f.kinds.forEach(k => { kindToFrom[k] = i; }));
    const howIndex = {};
    HOW.forEach((h, i) => { howIndex[h.key] = i; h.label = (m.LINK_KINDS[h.key] || {}).label || h.key; });
    const parts = m.PARTS.filter(p => p.key !== 'axioms');
    const partIndex = {};
    parts.forEach((p, i) => { partIndex[p.key] = i; });

    /* Count the triples. */
    const triples = {}, unplaced = [];
    m.edges.forEach(e => {
      const from = m.byId[e.from], part = (m.info[e.to] || {}).part;
      const fi = from ? kindToFrom[from.k] : undefined, hi = howIndex[e.kind], pi = partIndex[part];
      if (fi == null || hi == null || pi == null) { unplaced.push(e); return; }
      const key = fi + '|' + hi + '|' + pi;
      (triples[key] = triples[key] || { fi, hi, pi, n: 0, edges: [] }).n++;
      triples[key].edges.push(e);
    });
    const flows = Object.values(triples);
    const total = flows.reduce((s, f) => s + f.n, 0);
    if (!total) {
      el.append(K.el('p', { class: 'empty', text: 'The map has no arrows to count yet.' }));
      return null;
    }

    /* The nodes of each column, with their totals; a node with no arrows is left out. */
    const mk = (items, idx, labelOf) => items.map((it, i) => ({ i, it, label: labelOf(it),
      n: flows.filter(f => f[idx] === i).reduce((s, f) => s + f.n, 0) })).filter(d => d.n > 0);
    const cols = [
      mk(FROM, 'fi', f => f.label),
      mk(HOW, 'hi', h => h.label),
      mk(parts, 'pi', p => (SHORT[p.key] || [p.label, p.label])[narrow ? 1 : 0])
    ];
    const idxOf = ['fi', 'hi', 'pi'];

    /* Geometry. Each node has its one-line label in the space just above it. */
    const nw = 10, labelH = 22, headH = 26, H = narrow ? 470 : 540;
    const maxN = Math.max.apply(null, cols.map(c => c.length));
    const k = (H - maxN * labelH) / total;
    /* On a wide screen the outer columns carry their labels outside, in a gutter, so no band crosses them;
       on a narrow one every label sits in the gap above its node. */
    const labelFont = '600 11px ' + K.css('--font-display');
    const side = !narrow && W >= 860;
    const gutter = ci => side ? Math.ceil(Math.max(...cols[ci].map(d => K.measure(d.label + ' ' + d.n, labelFont)))) + 12 : 0;
    const gL = gutter(0), gR = gutter(2);
    const xs = [gL, Math.round(gL + (W - gL - gR - nw) / 2), W - gR - nw];
    cols.forEach((col, ci) => {
      const extra = H - col.length * labelH - total * k;
      let y = headH;
      col.forEach((d, j) => {
        y += labelH + (j > 0 && col.length > 1 ? extra / (col.length - 1) : 0);
        d.x = xs[ci]; d.y = y; d.h = d.n * k; d.col = ci;
        y += d.h;
      });
    });
    const nodeAt = cols.map(col => { const o = {}; col.forEach(d => { o[d.i] = d; }); return o; });

    /* Where each band sits in each node: ordered so bands fan out with few crossings. */
    const place = (ci, order) => {
      const off = {};
      flows.slice().sort(order).forEach(f => {
        const d = nodeAt[ci][f[idxOf[ci]]];
        off[d.i] = off[d.i] || 0;
        f['y' + ci] = d.y + off[d.i]; off[d.i] += f.n * k;
      });
    };
    place(0, (a, b) => a.fi - b.fi || a.hi - b.hi || a.pi - b.pi);
    place(1, (a, b) => a.hi - b.hi || a.fi - b.fi || a.pi - b.pi);
    place(2, (a, b) => a.pi - b.pi || a.hi - b.hi || a.fi - b.fi);

    const fullH = headH + H + 8;
    const svg = K.svg('svg', { width: W, height: fullH, viewBox: `0 0 ${W} ${fullH}`, role: 'group',
      'aria-label': `Alluvial diagram of ${total} arrows: the kind of box each leaves, how it is justified, and the part it enters.` });
    const defs = K.svg('defs');
    svg.append(defs);

    /* Fills: a translucent band in the justification's color; the words-only kinds are hatched. */
    const fillOf = {}, nodeFill = {}, swatch = {};
    HOW.forEach((h, i) => {
      const c = K.color(h.cat);
      if (h.hatch) {
        const id = 'flow-hatch-' + h.key;
        defs.append(K.svg('pattern', { id, width: 6, height: 6, patternUnits: 'userSpaceOnUse', patternTransform: 'rotate(45)' }, [
          K.svg('rect', { width: 6, height: 6, fill: rgba(c, h.a) }),
          K.svg('rect', { width: 2.2, height: 6, fill: c })]));
        fillOf[i] = `url(#${id})`; nodeFill[i] = `url(#${id})`;
        swatch[i] = `repeating-linear-gradient(45deg, ${c} 0 2px, ${rgba(c, h.a)} 2px 5px)`;
      } else {
        fillOf[i] = rgba(c, h.a);
        nodeFill[i] = h.a < 0.5 ? rgba(c, Math.min(1, h.a + 0.25)) : c;
        swatch[i] = h.a < 0.5 ? rgba(c, h.a) : c;
      }
    });

    /* Column headings. */
    const heads = ['Arrow leaves', 'Justified by', 'Arrow enters'];
    const anchors = ['start', 'middle', 'end'];
    const headX = [0, xs[1] + nw / 2, W];
    heads.forEach((t, ci) => svg.append(K.svg('text', { x: headX[ci], y: 13, 'text-anchor': anchors[ci], class: 'title', text: t })));

    /* Bands. Bigger ones first, so a thin band is never hidden under a thick one. */
    const bandLayer = K.svg('g'), nodeLayer = K.svg('g'), labelLayer = K.svg('g');
    svg.append(bandLayer, nodeLayer, labelLayer);
    const bands = [];
    const nameFrom = f => FROM[f.fi].label, nameHow = f => HOW[f.hi].label, namePart = f => parts[f.pi].label;
    function focus(pred) {
      bands.forEach(b => { b.el.style.opacity = !pred || pred(b.f) ? '1' : '0.18'; });
    }
    flows.slice().sort((a, b) => b.n - a.n).forEach(f => {
      const h = f.n * k;
      const xL = xs[0] + nw, xM0 = xs[1], xM1 = xs[1] + nw, xR = xs[2];
      const c1 = (xL + xM0) / 2, c2 = (xM1 + xR) / 2;
      const y0 = f.y0, y1 = f.y1, y2 = f.y2;
      const d = `M${xL},${y0}C${c1},${y0} ${c1},${y1} ${xM0},${y1}L${xM1},${y1}C${c2},${y1} ${c2},${y2} ${xR},${y2}` +
        `L${xR},${y2 + h}C${c2},${y2 + h} ${c2},${y1 + h} ${xM1},${y1 + h}L${xM0},${y1 + h}` +
        `C${c1},${y1 + h} ${c1},${y0 + h} ${xL},${y0 + h}Z`;
      const word = K.plural(f.n, 'arrow', 'arrows');
      const p = K.svg('path', { d, fill: fillOf[f.hi], tabindex: 0, style: 'cursor:pointer;transition:opacity .12s',
        'aria-label': `${word} from ${nameFrom(f).toLowerCase()} by ${nameHow(f).toLowerCase()} into ${namePart(f)}` });
      bandLayer.append(p);
      bands.push({ el: p, f });
      K.hover(p, () => {
        const ex = f.edges.slice(0, 4).map(e => K.esc((m.byId[e.from] || {}).t + ' to ' + (m.byId[e.to] || {}).t));
        return `<b>${K.esc(word)}</b>` +
          K.tipRow('Leaves', nameFrom(f)) + K.tipRow('Justified by', nameHow(f), HOW[f.hi].cat) +
          K.tipRow('Enters', SHORT[parts[f.pi].key] ? SHORT[parts[f.pi].key][1] : namePart(f)) +
          `<div class="k" style="margin-top:.35rem">${ex.join('<br>')}${f.n > 4 ? '<br>and ' + (f.n - 4) + ' more' : ''}</div>`;
      }, () => focus(g => g === f), () => focus(null));
    });

    /* Nodes and their labels. */
    const neutral = K.css('--muted');
    cols.forEach((col, ci) => col.forEach(d => {
      const fill = ci === 1 ? nodeFill[d.i] : neutral;
      nodeLayer.append(K.svg('rect', { x: d.x, y: d.y, width: nw, height: Math.max(1, d.h), rx: 2, fill }));
      /* Label: name then count, one line above the node, clipped to its share of the width. */
      const count = String(d.n);
      const room = (ci === 1 ? W / 2 - 10 : W / 2 - 24) - K.measure(' ' + count, labelFont) - 4;
      const out = side && ci !== 1;
      const name = out ? d.label : K.clip(d.label, Math.max(40, room), labelFont);
      const tx = out ? (ci === 0 ? d.x - 8 : d.x + nw + 8) : ci === 0 ? d.x : ci === 1 ? d.x + nw / 2 : d.x + nw;
      const ty = out ? d.y + Math.max(d.h, 1) / 2 + 4 : d.y - 6;
      const anchor = out ? (ci === 0 ? 'end' : 'start') : anchors[ci];
      const t = K.svg('text', { x: tx, y: ty, 'text-anchor': anchor, 'paint-order': 'stroke',
        stroke: 'var(--surface)', 'stroke-width': 4, 'stroke-linejoin': 'round' }, [
        K.svg('tspan', { class: 'ink', 'font-weight': 600, text: name }),
        K.svg('tspan', { text: ' ' + count })]);
      labelLayer.append(t);
      /* Hit area: the node and its label. */
      const lw = K.measure(name + ' ' + count, labelFont) + 6;
      const hx = out ? (ci === 0 ? d.x - lw - 6 : d.x - 3) : ci === 0 ? d.x - 3 : ci === 1 ? d.x + nw / 2 - lw / 2 : d.x + nw - lw + 3;
      const hit = K.svg('rect', { class: 'hit', x: hx, y: out ? d.y - 3 : d.y - labelH + 2,
        width: out ? lw + nw + 9 : Math.max(lw, nw + 6), height: out ? Math.max(d.h, 14) + 6 : d.h + labelH, rx: 4, tabindex: 0,
        'aria-label': `${d.label}: ${K.plural(d.n, 'arrow', 'arrows')}` });
      labelLayer.append(hit);
      const key = idxOf[ci];
      K.hover(hit, () => {
        const mine = flows.filter(f => f[key] === d.i);
        const by = {};
        const other = ci === 1 ? 'pi' : 'hi';
        mine.forEach(f => { by[f[other]] = (by[f[other]] || 0) + f.n; });
        const rows = Object.keys(by).map(Number).sort((a, b) => a - b).map(j => ci === 1
          ? K.tipRow(SHORT[parts[j].key] ? SHORT[parts[j].key][1] : parts[j].label, by[j])
          : K.tipRow(HOW[j].label, by[j], HOW[j].cat)).join('');
        const lead = ci === 0 ? `leave ${FROM[d.i].tip}` : ci === 1 ? `are justified this way: ${HOW[d.i].note}`
          : `enter ${parts[d.i].label}`;
        return `<b>${K.esc(K.plural(d.n, 'arrow', 'arrows'))}</b> <span class="k">${K.esc(lead)}</span>` +
          `<div style="margin-top:.35rem">${rows}</div>`;
      }, () => focus(f => f[key] === d.i), () => focus(null));
    }));

    /* Legend: the justifications, with their counts, in the fixed order. */
    const legend = K.legend(cols[1].map(d => {
      const h = HOW[d.i];
      return { label: h.label, count: d.n, color: K.color(h.cat), fillColor: swatch[d.i] };
    }));
    el.append(legend);
    el.append(svg);
    if (unplaced.length) el.append(K.el('p', { class: 'how', text: K.plural(unplaced.length, 'arrow', 'arrows') +
      ' could not be placed in a column and are left out.' }));


    const rows = flows.slice().sort((a, b) => a.fi - b.fi || a.hi - b.hi || a.pi - b.pi).map(f => ({
      from: nameFrom(f), how: nameHow(f), to: namePart(f), n: f.n, share: f.n / total
    }));
    return {
      columns: [
        { key: 'from', label: 'Arrow leaves' },
        { key: 'how', label: 'Justified by' },
        { key: 'to', label: 'Arrow enters' },
        { key: 'n', label: 'Arrows', num: true },
        { key: 'share', label: 'Share of all arrows', num: true, fmt: v => (100 * v).toFixed(1) + '%' }
      ],
      rows
    };
  }

  window.StatusPage.add({
    id: 'flow',
    order: 40,
    short: 'How arrows are justified',
    /* A checkable title, from the counts now. */
    title(ctx) {
      const c = ctx.model.counts, by = c.byKind || {};
      if (!c.arrows) return 'How the arrows of the map are justified';
      return `Lean proofs connect ${by.proof || 0} of ${c.arrows} arrows. The map lists ${by.premise || 0} premises.`;
    },
    lede(ctx) {
      const premises = ctx.model.edges.filter(e => e.kind === 'premise');
      const matched = premises.filter(e => e.path).length;
      return `Read from left to right. Each band groups arrows by their starting point, evidence and destination. ` +
        `The wider the band, the more arrows it represents. The index matches ${matched} of the ${premises.length} ` +
        'premises to Lean statements. The other premises still need review.';
    },
    how: 'Every arrow on the map is counted once. The left column is the kind of box it leaves (the setting and the ' +
      'nine axioms count together). The middle column is the kind recorded for it by the map\'s checker from the ' +
      'compiled Lean proofs: a <b>Lean proof</b> is a proof path between the two boxes\' theorems; a <b>stated ' +
      'premise</b> is an input recorded on the map; <b>cited</b> and <b>open</b> arrows leave or ' +
      'enter a cited or open box; <b>no Lean proof yet</b> joins two checked boxes with no proof path between them; ' +
      'and <b>argued in words</b> (hatched) is a dependency explained only in prose. The right column is the part ' +
      'of the derivation of the box it enters. Band width is the number of arrows. Hover a band or a column label ' +
      'for its counts; the table lists every band.',
    render
  });
})();
