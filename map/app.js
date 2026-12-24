/* Proof map: draws the boxes and arrows, zoom and pan, the inspector, and the list view. */
(function () {
  'use strict';
  const NODES = window.MAP_NODES || [], LINKS = window.MAP_LINKS || {};
  const RECENT = window.MAP_RECENT || [];
  const SOURCES = window.MAP_SOURCES || {};
  if (!NODES.length || !window.MapLayout) return;
  const stats = window.MAP_LEAN;
  const LEAN_NOTE = (stats ? `The two foundations have ${stats.files} proof files and ${stats.theorems.toLocaleString('en-US')} theorems and lemmas. ` : '') +
    'A checked box means Lean accepted a statement from the hypotheses in its proof. The audit checks for skipped proofs and new axioms. Deciding whether those hypotheses describe nature takes physical evidence.';
  const L = window.MapLayout.compute(NODES), G = L.G, NS = 'http://www.w3.org/2000/svg';
  const KIND = { logic: 'Lean axiom', ax: 'Physics axiom', standard: 'Math', strict: 'Physics',
    constant: 'Numerical input',
    pr: 'Other Lean proof', as: 'Assumed', ci: 'Cited', op: 'Unsolved', solved: 'Solved' };
  const startingPoint = n => n.k === 'ax' || n.k === 'logic' || n.k === 'constant';
  const displayKind = n => n.solved && n.status === 'standard' ? 'solved' : n.status;
  const numbered = n => startingPoint(n) || /^[MPU][1-9]\d*$/.test(n.code);
  const byId = {}; NODES.forEach(n => { byId[n.id] = n; });
  const $ = id => document.getElementById(id);
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const many = (n, one, more) => n + ' ' + (n === 1 ? one : more);
  function el(tag, attrs, text) {
    const e = document.createElementNS(NS, tag);
    for (const k in attrs) if (attrs[k] != null) e.setAttribute(k, attrs[k]);
    if (text != null) e.textContent = text;
    return e;
  }

  /* ---------- the graph ---------- */
  const up = {}, down = {};
  const MODEL = window.MapModel ? window.MapModel.build({ nodes: NODES, links: LINKS, layout: { compute: () => L },
    sources: SOURCES, status: window.MAP_STATUS || {} }) : null;
  /* An arrow between two results that Lean does not check (no proof path, or argued in words) is a gap,
     as on the status page. It is drawn as an other link in the gap color. */
  const KINDS = (window.MapModel && window.MapModel.LINK_KINDS) || {};
  L.edges.forEach((e, i) => {
    e.evidence = LINKS[e.from + '>' + e.to] || {kind: 'unknown'};
    e.checked = MODEL?.edges[i];
    const {kind, path} = e.evidence;
    e.style = kind === 'logical' || kind === 'numerical' || kind === 'proof' ? kind : kind !== 'premise' ? 'words' :
      path && path.length >= 2 ? 'checked-input' : 'premise';
    e.gap = e.style === 'words' && (KINDS[e.evidence.kind] || { cat: 'arrow' }).cat === 'arrow';
    (up[e.to] = up[e.to] || []).push(e);
    (down[e.from] = down[e.from] || []).push(e);
  });
  const arrowKinds = new Set(L.edges.map(e => e.checked?.dotted ? 'disjoint' :
    e.gap ? 'gap' : e.evidence.kind === 'cited' ? 'cited' : e.style));
  for (const style of ['disjoint', 'premise', 'cited', 'gap']) {
    for (const legend of document.querySelectorAll('.arrows .' + style + ', .akey-pop .' + style))
      legend.hidden = !arrowKinds.has(style);
  }
  function reach(id, map, key) {
    const seen = new Set(), stack = [id];
    while (stack.length) (map[stack.pop()] || []).forEach(e => { if (!seen.has(e[key])) { seen.add(e[key]); stack.push(e[key]); } });
    return seen;
  }
  const byPlace = (p, q) => L.byId[p.id].r - L.byId[q.id].r || L.byId[p.id].cx - L.byId[q.id].cx;
  /* The model checks all branches for proof status. unproved: the
     assumed, cited or open boxes on every route above; unprovedSome: those on some routes only. */
  const boxesOf = ds => ds.filter(d => d.type !== 'arrow').map(d => d.node).sort(byPlace);
  NODES.forEach(n => {
    n.anc = MODEL?.info[n.id].ancestors ?? reach(n.id, up, 'from');
    n.desc = MODEL?.info[n.id].descendants ?? reach(n.id, down, 'to');
    // The map and status ledger use the same proof classification.
    // Keep the underlying proof kind for the graph and the Lean evidence.
    n.status = n.k;
    if (MODEL) {
      const i = MODEL.info[n.id];
      n.status = i.proofStatus;
      n.unproved = boxesOf(i.debts); n.unprovedSome = boxesOf(i.someRoutes);
    } else {
      n.unproved = [...n.anc].map(i => byId[i]).filter(m => !startingPoint(m) && m.k !== 'pr').sort(byPlace);
      n.unprovedSome = [];
    }
  });

  const catalogue = window.createCatalogue({ byId, kinds: KIND, esc, byPlace });

  /* ---------- drawing ---------- */
  /* ?theme=dark or ?theme=light overrides the system setting, as on the status page. */
  const themeParam = new URLSearchParams(location.search).get('theme');
  if (/^(dark|light)$/.test(themeParam || '')) document.documentElement.dataset.theme = themeParam;
  const svg = $('map'), world = el('g', { id: 'world', class: 'all-links' });
  const gReg = el('g', { class: 'regions', 'aria-hidden': 'true' });
  const gEdge = el('g', { 'aria-hidden': 'true' }), gNode = el('g');
  [gEdge, gReg, gNode].forEach(g => world.appendChild(g));
  svg.appendChild(world);

  /* Text widths, measured with the page's own fonts. */
  const rootStyle = getComputedStyle(document.documentElement);
  const DISPLAY = rootStyle.getPropertyValue('--font-display').trim() || 'system-ui, sans-serif';
  const MONO = rootStyle.getPropertyValue('--font-mono').trim() || 'monospace';
  const pen = document.createElement('canvas').getContext('2d');
  function measure(text, font) { pen.font = font; return pen.measureText(text).width; }

  const sideLabels = ['Constants', 'Physics Axioms'];
  const mathBoxes = NODES.filter(n => n.k === 'logic').map(n => L.byId[n.id]);
  const mathTitle = el('text', { class: 'region axiom-title', x: L.W / 2, y: 50, dy: '0.35em' }, 'Math Axioms');
  gReg.appendChild(mathTitle);
  const axiomTitles = L.sides.map((column, i) => {
    const x = i ? L.W - G.MARGIN / 2 : G.MARGIN / 2;
    const y = (column[0].cy + column.at(-1).cy) / 2;
    const text = el('text', { class: 'region axiom-title', transform: `translate(${x} ${y})` });
    const lines = sideLabels[i].split(' ');
    lines.forEach((word, j) => text.append(el('tspan', { x: 0, y: (lines.length === 1 ? 0.35 : j * 1.1 - 0.2) + 'em' }, word)));
    gReg.appendChild(text);
    const width = Math.max(...lines.map(word => measure(word, '700 100px ' + DISPLAY)));
    return { text, maxSize: (G.MARGIN - 80) * 100 / width };
  });

  // Wide fallback targets sit behind every visible stroke. A nearby link
  // must not capture the pointer when it is directly over another arrow.
  const gHits = el('g', { class: 'edge-hits' });
  gEdge.appendChild(gHits);
  L.edges.forEach((e, i) => {
    e.hit = el('path', { class: 'edge-hit', d: e.d + 'L' + e.pts.at(-1) });
    e.path = el('path', { class: 'edge ' + edgeStyle(e) + (e.gap ? ' gap' : ''), d: e.d,
      'data-from': e.from, 'data-to': e.to, 'data-kind': e.evidence.kind });
    e.tip = el('polygon', { class: 'head' + (e.gap ? ' gap' : ''), points: e.head });
    const a = L.byId[e.from], b = L.byId[e.to];
    if (a.side != null && b.side == null) {
      e.path.classList.add('from-axiom');
      // Scale a horizontal arrowhead around its tip, as for vertical links.
      e.tip.style.transformOrigin = a.side ? '0% 50%' : '100% 50%';
    }
    const proof = byId[e.to].status;
    if (!e.gap && (proof === 'standard' || proof === 'strict')) {
      e.path.classList.add(proof);
      e.tip.classList.add(proof);
    }
    if (b.r - a.r > 3 || Math.abs(a.cx - b.cx) > 3 * G.COLW) e.path.classList.add('long');
    if (up[e.to].length > 7) e.tip.classList.add('crowded');
    for (const part of [e.hit, e.path, e.tip]) {
      part.dataset.edge = i;
      if (e.shortcut && !e.gap) part.classList.add('shortcut');
    }
    gHits.appendChild(e.hit);
    gEdge.append(e.path, e.tip);
  });

  // Lift a single link above crossings, without changing the selected proof.
  const trace = el('g', { class: 'trace' }), halo = el('path');
  trace.appendChild(halo);
  gEdge.appendChild(trace);
  let traced = null, nextArrow;
  function traceEdge(edge) {
    if (edge === traced) return;
    if (traced) {
      nextArrow.before(traced.path, traced.tip);
      for (const id of [traced.from, traced.to]) nodeEl[id].classList.remove('traced');
    }
    traced = edge;
    halo.setAttribute('d', edge ? edge.d : '');
    if (!edge) { placeTip(); return; }
    nextArrow = edge.tip.nextSibling;
    trace.append(edge.path, edge.tip);
    for (const id of [edge.from, edge.to]) nodeEl[id].classList.add('traced');
  }

  /* Frame the heading together with the boxes at the edges of its section. */
  const topic = $('zoom-topic');
  const sources = [
    { name: 'Math Axioms', boxes: [...mathBoxes, { x: L.W / 2, y: 0, w: 0, h: 120 }] },
    { name: 'Mathematics', boxes: NODES.filter(n => n.mathReview && !n.solved).map(n => L.byId[n.id]) },
    ...L.sides.map((boxes, i) => ({ name: sideLabels[i], boxes }))
  ].filter(r => r.boxes.length);
  sources.forEach(s => topic.add(new Option(s.name, s.name)));
  // Balance longer subject titles across two lines inside their reserved space.
  const headingWidth = s => measure(s, '700 100px ' + DISPLAY);
  const regions = L.headings.map(heading => {
    const { name, cx: x, y: top, w, ids } = heading;
    const y = top + G.NODEH / 2;
    const text = el('text', { class: heading.openKind ? 'region research ' + heading.openKind : 'region',
      transform: `translate(${x} ${y})`, 'aria-label': name });
    let lines = [name], width = headingWidth(name);
    if (width > w - 20) {
      for (const match of name.matchAll(/ /g)) {
        const parts = [name.slice(0, match.index), name.slice(match.index + 1)];
        const widest = Math.max(...parts.map(headingWidth));
        if (widest < width) { lines = parts; width = widest; }
      }
    }
    lines.forEach((line, i) => text.append(el('tspan', { x: 0,
      y: (0.35 + (i - (lines.length - 1) / 2) * 1.04) + 'em' }, line)));
    gReg.appendChild(text);
    topic.add(new Option(name, name));
    // Keep neighboring subject names apart at Fit zoom on small screens.
    const maxSize = Math.min((w - 20) * 100 / width, G.ROWH / (lines.length > 1 ? 2.24 : 1.4));
    return { name, text, maxSize, openKind: heading.openKind, boxes: [heading, ...ids.map(id => L.byId[id])] };
  });
  const headings = [...regions, ...axiomTitles, { text: mathTitle, maxSize: 116 }];

  /* The outline of a box. The fill of a color mode is the same shape set in by `inset`, leaving a mat
     of the surface color, so the status outline keeps its contrast against any step of the ramp. */
  function shape(n, b, inset, cls) {
    const i = inset || 0, x = b.x + i, y = b.y + i, w = b.w - 2 * i, h = b.h - 2 * i;
    if (n.k === 'as') {
      const c = Math.max(2, 11 - i * 0.6);
      return el('path', { class: cls, d: `M${x + c} ${y}H${x + w - c}L${x + w} ${y + c}V${y + h - c}L${x + w - c} ${y + h}H${x + c}L${x} ${y + h - c}V${y + c}Z` });
    }
    const rx = n.k === 'op' ? 24 : numbered(n) ? 20 : n.k === 'ci' ? 1.5 : 18;
    return el('rect', { class: cls, x: x, y: y, width: w, height: h, rx: Math.max(1, rx - i) });
  }
  const GLYPH = { pr: 'M-4 .5l2.7 2.8 5.3-6.2', as: 'M-4.2 0H4.2M0-4.2V4.2', ci: 'M-2.3-3.6v3.3M2.3-3.6v3.3' };
  /* The status badge sits on the top left corner and the +N tag on the top right corner, clear of the text
     and of the arrowheads, which arrive between a fifth and four fifths of the width. */
  const CORNER = { op: 5.5, as: 4, ci: 2.5 };
  const isFresh = n => RECENT.some(r => r.id === n.id);
  const defs = el('defs');
  svg.appendChild(defs);
  const nodeEl = {}, order = NODES.slice().sort(byPlace);
  order.forEach((n, i) => {
    const b = L.byId[n.id], extra = n.k === 'pr' ? n.unproved.length : 0;
    const above = many(extra, 'assumed, cited or open box', 'assumed, cited or open boxes') + ' on every route above';
    const questions = catalogue.questionCount(n.id);
    const research = questions ? many(questions, 'related research question', 'related research questions') : '';
    const tasks = catalogue.proofCount(n.id);
    const taskLabel = many(tasks, 'proof task', 'proof tasks');
    const g = el('g', {
      class: 'node ' + n.k + (n.status === n.k ? '' : ' ' + n.status) + (displayKind(n) === 'solved' ? ' solved' : ''),
      'data-id': n.id, role: 'button', tabindex: i === 0 ? 0 : -1,
      'aria-label': n.t + '. ' + KIND[displayKind(n)] + (isFresh(n) ? '. Recently proved' : '') + (extra ? '. ' + above : '') + (tasks ? '. ' + taskLabel : '') + (research ? '. ' + research : '') + '.'
    });
    g.appendChild(shape(n, b, -5, 'ring'));
    g.appendChild(shape(n, b, 0, 'shape'));
    g.appendChild(shape(n, b, 3.5, 'cfill'));
    const clip = el('clipPath', { id: 'nclip-' + n.id, clipPathUnits: 'userSpaceOnUse' });
    clip.appendChild(el('rect', { x: b.x + 1, y: b.y + 1, width: b.w - 2, height: b.h - 2 }));
    defs.appendChild(clip);
    const copy = el('g', { class: 'copy', 'clip-path': 'url(#nclip-' + n.id + ')' });
    g.appendChild(copy);
    n._copy = copy; n._box = b;
    if (!startingPoint(n)) {
      const o = CORNER[n.k] || 5;
      const badge = el('g', { class: 'badge', transform: `translate(${b.x + o} ${b.y + o})` });
      badge.appendChild(el('circle', { r: 8.6 }));
      badge.appendChild(n.k === 'op' ? el('text', { y: 4, 'text-anchor': 'middle' }, '?') : el('path', { d: GLYPH[n.k] }));
      g.appendChild(badge);
    }
    if (extra) {
      const tag = '+' + extra, pw = tag.length > 2 ? 29 : 25, cx = b.x + b.w - 3, cy = b.y;
      const m = el('g', { class: 'plus' });
      m.appendChild(el('title', {}, tag + ': ' + above));
      m.appendChild(el('rect', { x: cx - pw / 2, y: cy - 8, width: pw, height: 16, rx: 8 }));
      m.appendChild(el('text', { x: cx, y: cy + 3.6 }, tag));
      g.appendChild(m);
    }
    if (tasks) {
      const tag = el('g', { class: 'task-count', transform: `translate(${b.x + b.w - 5} ${b.y + 2})` });
      tag.appendChild(el('title', {}, taskLabel));
      tag.appendChild(el('rect', { x: -15, y: -11, width: 30, height: 22, rx: 7 }));
      tag.appendChild(el('text', { y: 5 }, tasks));
      g.appendChild(tag);
    }
    if (questions) {
      const note = el('g', { class: 'questions', transform: `translate(${b.x + b.w - 6} ${b.y + b.h - 3})` });
      note.appendChild(el('title', {}, research));
      note.appendChild(el('rect', { x: -12, y: -9, width: 24, height: 18, rx: 9 }));
      note.appendChild(el('text', { y: 4, 'text-anchor': 'middle' }, '?' + questions));
      g.appendChild(note);
    }
    gNode.appendChild(g); nodeEl[n.id] = g;
  });

  /* ---------- highlight ---------- */
  let pinned = null, hovered = null, kindFilter = null;
  function paint() {
    traceEdge(null);
    const id = hovered || pinned, on = new Set();
    let upSet = null, downSet = null;
    if (id) {
      upSet = new Set(byId[id].anc); upSet.add(id);
      downSet = new Set(byId[id].desc); downSet.add(id);
      upSet.forEach(v => on.add(v)); downSet.forEach(v => on.add(v));
    } else if (kindFilter) {
      for (const n of NODES) {
        if (kindFilter === 'ax' ? startingPoint(n) : displayKind(n) === kindFilter) on.add(n.id);
      }
    } else if (searchSet) searchSet.forEach(v => on.add(v));
    world.classList.toggle('dim', !!(id || kindFilter || searchSet));
    world.classList.toggle('show-open', !id && kindFilter === 'op');
    // A proof filter keeps its inputs legible, including the Lean axioms.
    const inputs = new Set();
    if (!id && (kindFilter === 'standard' || kindFilter === 'strict' || kindFilter === 'solved')) {
      for (const key of on) for (const parent of byId[key].anc) inputs.add(parent);
    }
    placeTip();
    NODES.forEach(n => {
      const active = on.has(n.id), input = !active && inputs.has(n.id), selected = n.id === pinned;
      if (!!n._on !== active) nodeEl[n.id].classList.toggle('on', n._on = active);
      if (!!n._input !== input) nodeEl[n.id].classList.toggle('input', n._input = input);
      if (!!n._selected !== selected) nodeEl[n.id].classList.toggle('sel', n._selected = selected);
    });
    L.edges.forEach(e => {
      const isUp = !!upSet && upSet.has(e.from) && upSet.has(e.to);
      const isDown = !!downSet && downSet.has(e.from) && downSet.has(e.to);
      const input = !id && !!kindFilter && (kindFilter === 'ax' ? on.has(e.from) :
        on.has(e.to) || inputs.has(e.to));
      // A hover usually changes a few paths. Leave unrelated SVG elements alone.
      const direct = e.from === id || e.to === id, active = isUp || isDown, below = isDown && !isUp;
      if (!!e.direct === direct && !!e.on === active && !!e.input === input && !!e.down === below) return;
      for (const x of [e.hit, e.path, e.tip]) {
        if (!!e.direct !== direct) x.classList.toggle('direct', direct);
        if (!!e.on !== active) x.classList.toggle('on', active);
        if (!!e.input !== input) x.classList.toggle('input', input);
        if (!!e.down !== below) x.classList.toggle('down', below);
      }
      e.direct = direct; e.on = active; e.input = input; e.down = below;
    });
  }

  /* ---------- inspector ---------- */
  /* #panel scrolls; its content is drawn into #panel-body, under the close and size buttons. */
  const scroller = $('panel'), panel = $('panel-body');
  /* the button strip turns opaque once the panel has scrolled */
  scroller.addEventListener('scroll', () => scroller.classList.toggle('scrolled', scroller.scrollTop > 0), { passive: true });
  /* A formula in running text keeps the punctuation after it on its line. */
  function gluePunctuation(elm) {
    elm.querySelectorAll('.katex').forEach(k => {
      if (k.closest('.eq, .nw')) return;
      const host = k.parentNode.tagName === 'SPAN' && k.parentNode.childNodes.length === 1 ? k.parentNode : k;
      const next = host.nextSibling;
      if (!next || next.nodeType !== 3) return;
      const m = /^[.,;:!?)\]’”]+/.exec(next.nodeValue);
      if (!m) return;
      const nw = document.createElement('span');
      nw.className = 'nw';
      host.parentNode.insertBefore(nw, host);
      nw.appendChild(host);
      nw.appendChild(document.createTextNode(m[0]));
      next.nodeValue = next.nodeValue.slice(m[0].length);
    });
  }
  function math(elm) {
    if (!window.renderMathInElement) return;
    try {
      window.renderMathInElement(elm, { delimiters: [{ left: '\\[', right: '\\]', display: true }, { left: '\\(', right: '\\)', display: false }],
        ignoredClasses: ['eq'], throwOnError: false });
      gluePunctuation(elm);
    } catch (err) { /* the raw formula stays readable */ }
  }
  /* A display formula that can wrap. KaTeX cannot break a display formula, and many of these are
     statements in words, so the words in \text{} are set as running text in the formula's font and the
     math between them in display style. A line breaks at a space in the words, at a top-level \quad,
     \; or control space, and after a relation. Lines of an aligned block become lines of their own. */
  /* A sized delimiter, \big( or \Bigr], opens (+1) or closes (-1) a pair the way \left and \right do;
     a bare \big| is neither. */
  function sized(cmd, rest) {
    const m = /^(big|Big|bigg|Bigg)([lr]?)$/.exec(cmd);
    if (!m) return 0;
    if (m[2]) return m[2] === 'l' ? 1 : -1;
    if (/^\s*(\(|\[|\\\{|\\langle|\\lvert|\\lVert|\\lfloor|\\lceil)/.test(rest)) return 1;
    if (/^\s*(\)|\]|\\\}|\\rangle|\\rvert|\\rVert|\\rfloor|\\rceil)/.test(rest)) return -1;
    return 0;
  }
  function texPieces(s) {
    const out = [];
    let buf = '', depth = 0, pair = 0, i = 0;
    const flush = () => { if (buf.trim()) out.push({ t: 'math', v: buf }); buf = ''; };
    while (i < s.length) {
      const c = s[i];
      if (c === '\\') {
        const m = /^\\([a-zA-Z]+|[^a-zA-Z])/.exec(s.slice(i)), cmd = m[1];
        const top = depth === 0 && pair === 0;
        if (top && /^(text|textrm|mbox)$/.test(cmd)) {
          let j = i + m[0].length;
          while (s[j] === ' ') j++;
          if (s[j] === '{') {
            let d = 1, e = j + 1;
            while (e < s.length && d) { if (s[e] === '\\') { e += 2; continue; } if (s[e] === '{') d++; else if (s[e] === '}') d--; e++; }
            const body = s.slice(j + 1, e - 1);
            if (!/[\\$]/.test(body)) { flush(); out.push({ t: 'text', v: body }); i = e; continue; }
          }
        }
        if (top && /^(quad|qquad| |;)$/.test(cmd)) { flush(); out.push({ t: 'gap', v: cmd }); i += m[0].length; continue; }
        if (cmd === 'left' || cmd === 'begin') pair++;
        else if (cmd === 'right' || cmd === 'end') pair--;
        else pair += sized(cmd, s.slice(i + m[0].length));
        buf += m[0]; i += m[0].length; continue;
      }
      if (c === '{') depth++; else if (c === '}') depth--;
      buf += c; i++;
    }
    flush();
    /* lone punctuation between words and a gap goes with the words */
    out.forEach((p, j) => { if (p.t === 'math' && /^\s*[,.;:]+\s*$/.test(p.v)) { p.t = 'text'; p.v = p.v.trim(); } });
    return out;
  }
  /* KaTeX breaks a line after a relation or a binary operator. Only the relation is a good place, so a
     top-level +, - or product is followed by \nobreak: |t_x - t_y| stays whole. A long sum held in one
     sized bracket, as in S = \int [ ... ], has no relation to break at, so directly inside the outer
     \big or \Big pair a line may break after a term; a bracket nested in it stays whole. */
  function keepTerms(v) {
    let out = '', depth = 0, pair = 0, big = 0;
    const keep = () => !depth && !pair && big !== 1;
    for (let i = 0; i < v.length; i++) {
      const c = v[i];
      if (c === '\\') {
        const m = /^\\([a-zA-Z]+|[^a-zA-Z])/.exec(v.slice(i)), cmd = m[1];
        if (cmd === 'left' || cmd === 'begin') pair++; else if (cmd === 'right' || cmd === 'end') pair--;
        else big += sized(cmd, v.slice(i + m[0].length));
        out += m[0]; i += m[0].length - 1;
        if (keep() && /^(cdot|times|pm|mp|otimes|oplus|circ)$/.test(cmd)) out += '\\nobreak ';
        continue;
      }
      if (c === '{') depth++; else if (c === '}') depth--;
      out += c;
      if (keep() && (c === '+' || c === '-')) out += '\\nobreak ';
    }
    return out;
  }
  function formulaLine(s) {
    const pieces = texPieces(s);
    /* A word written against a formula, as in \text{propagator}=, joins the formula as \text{}, so the
       two never break apart and the relation keeps its spacing. */
    pieces.forEach((p, j) => {
      const next = pieces[j + 1];
      if (!next || next.t === 'gap' || p.t === next.t || p.t === 'gap') return;
      if (p.t === 'text') {
        const w = /\S+$/.exec(p.v);
        if (w && !/[#%&_^~{}]/.test(w[0])) { p.v = p.v.slice(0, w.index); next.v = `\\text{${w[0]}}` + next.v; }
      } else {
        const w = /^\S+/.exec(next.v);
        if (w && !/[#%&_^~{}]/.test(w[0])) { next.v = next.v.slice(w[0].length); p.v += `\\text{${w[0]}}`; }
      }
    });
    return '<span class="fl">' + pieces.map(p => {
      if (p.t === 'gap') return p.v === 'qquad' ? '<span class="g2"> </span>' : p.v === 'quad' ? '<span class="g1"> </span>' : ' ';
      if (p.t === 'text') return p.v ? `<span class="tx">${esc(p.v)}</span>` : '';
      try { return window.katex.renderToString('\\displaystyle ' + keepTerms(p.v), { throwOnError: false }); }
      catch (err) { return esc(p.v); }
    }).join('') + '</span>';
  }
  function formulaHTML(s) {
    if (!window.katex) return esc('\\[' + s + '\\]');
    const env = /^\s*\\begin\{(aligned|gathered)\}([\s\S]*)\\end\{\1\}\s*$/.exec(s);
    const lines = env ? env[2].split(/\\\\/).map(l => l.replace(/&/g, '').trim()).filter(Boolean) : [s];
    return lines.map(formulaLine).join('');
  }
  /* A formula still too wide scrolls sideways, with a shadow at the edge that has more, and can take
     focus so the keyboard can scroll it. */
  function markWide() {
    panel.querySelectorAll('.eq').forEach(e => {
      const wide = e.scrollWidth > e.clientWidth + 1;
      e.classList.toggle('wide', wide);
      if (wide) { e.tabIndex = 0; e.setAttribute('role', 'region'); e.setAttribute('aria-label', 'Formula, scrolls sideways'); }
      else { e.removeAttribute('tabindex'); e.removeAttribute('role'); e.removeAttribute('aria-label'); }
    });
  }
  const link = (n, cls) => `<button type="button" class="link ${cls || ''}" data-go="${n.id}"><span class="dot ${n.status}"></span>${esc(n.t)}</button>`;
  const stepOf = n => n.targetRef ? 'Lean target' : (n.s && n.s.toLowerCase() !== KIND[displayKind(n)].toLowerCase()) ? n.s : n.k === 'ax' ? (/^a\d/.test(n.id) ? 'Part one' : 'Part two') : '';
  const pill = n => `<span class="pill ${n.status}">${KIND[displayKind(n)]}</span>`;
  function chain(n) {
    const rest = many(n.desc.size, 'displayed result uses', 'displayed results use') + ' it.';
    if (n.k === 'logic') return 'Lean reports this logical axiom in the compiled proofs. ' + rest;
    if (n.k === 'constant') return 'This is a numerical input. ' + rest;
    if (n.k === 'ax') {
      const others = NODES.filter(m => m.unnamed?.laws.includes(n.id)).length;
      return 'This is a physical premise. ' + rest +
        (others ? ' ' + many(others, 'more physics result assumes', 'more physics results assume') + ' it under another name.' : '');
    }
    if (n.k === 'op') return (n.complete ? 'Lean checks that the statement is a complete and well-formed proposition.' :
      'Lean checks that the condition is well formed. A solution must first construct the data that it speaks about.') +
      ' The problem remains open. Related results give background.';
    const info = MODEL?.info[n.id];
    if (displayKind(n) === 'solved') return 'This question is solved. Lean checked the proof using only standard logical axioms.';
    if (n.status === 'standard') return 'Lean checked this mathematical statement using only standard logical axioms. ' +
      'It refers to no physics axiom, experimental condition or physical constant. ' + rest;
    if (n.status === 'strict') {
      const tags = [...info.leanAxioms, ...info.constants].map(id => byId[id].code);
      return 'Lean traces this result to ' + new Intl.ListFormat('en').format(tags) +
        ' by name. The dependency check includes definitions, hypotheses and earlier proofs. ' + rest +
        (n.unnamed ? ' ' + n.unnamed.say : '');
    }
    return 'The proof index does not establish the full dependency chain for this result.';
  }
  const { lean, reader } = window.ProofLinks;
  const githubLink = (file, line, label) =>
    `<a href="${esc(lean(file, line, stats?.snapshot))}" target="_blank" rel="noopener noreferrer" title="View on GitHub">${label}</a>`;
  /* A declaration's text is its docstring and then its signature. The docstring is prose: its lines are
     joined, and a line that starts with * or - starts an item of a list. */
  function declParts(text) {
    const m = /^\s*\/--([\s\S]*?)-\/\s*([\s\S]*)$/.exec(text || '');
    return m ? { doc: m[1].trim(), sig: m[2].trim() } : { doc: '', sig: (text || '').trim() };
  }
  const inline = s => esc(s).replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/`([^`]+)`/g, '<code>$1</code>');
  function docHTML(doc) {
    return doc.split(/\n\s*\n/).map(par => {
      const items = [], lines = par.split('\n');
      let lead = [];
      lines.forEach(l => {
        if (/^\s*[*-]\s/.test(l)) items.push(l.replace(/^\s*[*-]\s+/, ''));
        else if (items.length) items[items.length - 1] += ' ' + l.trim();
        else lead.push(l.trim());
      });
      return (lead.length ? `<p>${inline(lead.join(' '))}</p>` : '') +
        (items.length ? `<ul>${items.map(t => `<li>${inline(t)}</li>`).join('')}</ul>` : '');
    }).join('');
  }
  /* The Lean names of a box. Each opens to its docstring and statement; a box with many names starts
     with them closed, so the panel stays short. */
  function leanName(ref) {
    return ref.split(':')[1];
  }
  function nodeNames(n) {
    if (n.k === 'logic') return `<div class="node-names"><span>Lean · <code>${esc(n.declaration)}</code></span></div>`;
    const refs = n.mainProof ? [n.mainProof, ...n.lean.filter(r => r !== n.mainProof)] : n.lean || [];
    const decls = window.MAP_DECLS || {};
    const id = `<span>Map ID <code>${esc(n.id)}</code></span>`;
    if (n.question) return `<div class="node-names">${id}<span>${n.complete ? 'Statement' : 'Condition'} in Lean · <a href="${esc(catalogue.targetURL(n.question))}"><code>UnsolvedTargets.${esc(n.target)}</code></a></span></div>`;
    const entry = ref => {
      const d = decls[ref], name = `<code>${esc(leanName(ref))}</code>`;
      return d ? githubLink(d.file, d.line, name) : name;
    };
    const first = refs.length ? `<span>Lean · ${entry(refs[0])}</span>` : '<span>No Lean declaration listed</span>';
    const more = refs.length > 1 ? `<details><summary>${many(refs.length - 1, 'more declaration', 'more declarations')}</summary>${refs.slice(1).map(entry).join('')}</details>` : '';
    return `<div class="node-names">${id}${first}${more}</div>`;
  }
  function leanList(n) {
    const decls = window.MAP_DECLS || {};
    const files = {};
    const fresh = new Set(RECENT.filter(r => r.id === n.id).map(r => r.name));
    const refs = n.targetRef ? [n.targetRef] : n.lean || [];
    refs.forEach(ref => {
      const i = ref.indexOf(':');
      (files[ref.slice(0, i)] = files[ref.slice(0, i)] || []).push({ name: ref.slice(i + 1), ref: ref });
    });
    const open = (n.lean || []).filter(ref => decls[ref] && decls[ref].text).length <= 3;
    return Object.keys(files).map(f => `<span class="file"><b>${esc(f)}.lean</b></span>` +
      files[f].map(item => {
        const d = decls[item.ref];
        const mark = fresh.has(item.name) ? ' new' : '';
        const badge = fresh.has(item.name) ? '<b class="fresh">new</b>' : '';
        const name = esc(leanName(item.ref)) + badge;
        const href = d ? lean(d.file, d.line, stats?.snapshot) : '';
        if (!(d && d.text)) return `<div class="decl bare">` + (d
          ? `<a class="thm${mark}" href="${href}" target="_blank" rel="noopener noreferrer">${name}</a>`
          : `<span class="thm${mark}">${name}</span>`) + '</div>';
        /* the name alone opens the details, and the link to the source sits inside them, so a
           summary never holds a second control */
        const p = declParts(d.text);
        const inputs = (up[n.id] || []).filter(e => e.evidence.path?.[0] === item.ref);
        const matched = inputs.length ? '<p class="matches">Incoming links matched to this theorem</p><div class="chips">' +
          inputs.map(e => link(byId[e.from], edgeStyle(e))).join('') + '</div>' : '';
        const definitions = (d.hyps || []).map(ref => {
          const input = decls[ref] || window.MAP_INPUTS[ref];
          const url = lean(input.file, input.line, stats?.snapshot);
          return `<details class="input-def"><summary>${esc(leanName(ref))}</summary>` +
            `<pre class="sig">${esc(input.text)}</pre><a class="src" href="${url}" target="_blank" rel="noopener noreferrer">Source on GitHub</a></details>`;
        }).join('');
        const expanded = open || item.ref === (n.mainProof || refs[0]) || n.k === 'as';
        const audit = ['theorem', 'lemma'].includes(d.kind)
          ? ` · <a class="src" href="status/?premise=all&amp;theorem=${encodeURIComponent(item.ref)}#theorems">Axiom audit</a>`
          : '';
        const full = d.signature ? '<p class="matches">Lean type including section parameters</p>' +
          `<pre class="sig">${esc(d.signature)}</pre>` +
          (d.signature.includes('⋯') ? '<p class="note">Lean abbreviates proof terms already supplied with ⋯. The source shows the arguments.</p>' : '') : '';
        const labels = /\(a\d+ :/.test(p.sig + d.signature) ?
          '<p class="note">Names such as a7 only label the hypotheses. They are not the numbers of the axioms.</p>' : '';
        return `<details class="decl"${expanded ? ' open' : ''}><summary><span class="thm${mark}">${name}</span></summary><div class="decl-in">` +
          (p.doc ? `<div class="doc">${docHTML(p.doc)}</div>` : '') + (p.sig ? `<pre class="sig">${esc(p.sig)}</pre>` : '') + full + labels +
          (definitions ? '<p class="matches">Project definitions in the input types</p>' + definitions : '') +
          matched + `<a class="src" href="${reader(item.ref)}">Read here</a> · <a class="src" href="${href}" target="_blank" rel="noopener noreferrer" aria-label="Line ${d.line} on GitHub, ${esc(item.name)}">Line ${d.line} on GitHub</a>${audit}</div></details>`;
      }).join('')).join('');
  }
  /* A reference is a key of MAP_SOURCES, optionally followed by # and a place in that work. */
  function sourceOf(ref) {
    const i = ref.indexOf('#');
    return { s: SOURCES[i < 0 ? ref : ref.slice(0, i)], at: i < 0 ? '' : ref.slice(i + 1) };
  }
  function sourceList(n) {
    const refs = (n.src || []).map(sourceOf).filter(r => r.s);
    if (!refs.length)
      return `<p class="note">${esc(n.srcNote || 'This box cites no publication.')}</p>`;
    return '<ul class="sources">' + refs.map(({ s, at }) =>
      `<li>${esc(s.a)}, <a href="${esc(s.u)}" target="_blank" rel="noopener noreferrer">${esc(s.t)}</a>, ` +
      `${esc(s.v)} (${esc(s.y)})${at ? `. <span class="at">${esc(at)}</span>` : ''}</li>`).join('') + '</ul>' +
      (n.srcNote ? `<p class="note">${esc(n.srcNote)}</p>` : '');
  }
  function recentList() {
    return RECENT.map(r => `<li><button type="button" class="link" data-go="${esc(r.id)}"><span class="dot ${byId[r.id].status}"></span><span><b>${esc(r.name)}</b> ${esc(r.say)}</span></button></li>`).join('');
  }
  const linkNotes = {
    premise: 'Unmatched premise. This input is listed on the map. The index has yet to find a matching Lean statement.',
    missing: 'Separate proofs. No dependency between the listed Lean theorems was found.',
    context: 'The physical interpretation is explained in words.',
    open: 'This arrow concerns an open question.',
    cited: 'A citation supplies this link.',
    unknown: 'This arrow has no current proof index entry.'
  };
  function edgeStyle(e) {
    return e.checked?.dotted ? 'disjoint' : e.style;
  }
  function evidence(e) {
    const {kind, path} = e.evidence;
    const label = '<b>' + esc(byId[e.from].t) + '</b> ';
    if (kind === 'logical') return '<li>' + label + 'Lean reports <code>' +
      esc(e.evidence.axioms[0]) + '</code> in the proof.</li>';
    if (!path || e.checked?.dotted) return '<li>' + label + (linkNotes[kind] || 'No verified path.') + '</li>';
    const note = kind === 'proof' ? 'The proof uses this result along the following path.' :
      kind === 'numerical' ? 'The statement or proof refers to this constant.' :
      e.evidence.argument ? 'An input type refers to this physical premise.' :
      'The dependency occurs through a definition or an earlier proof.';
    return '<li>' + label + note + ' <code>' + path.map(r => esc(leanName(r))).join(' → ') + '</code></li>';
  }
  let shownId = null, kept = null;
  function info(id) {
    const n = byId[id];
    const ups = (up[id] || []).slice().sort((p, q) => byPlace(byId[p.from], byId[q.from]));
    const downs = (down[id] || []).slice().sort((p, q) => byPlace(byId[p.to], byId[q.to]));
    let h = `<div class="meta">${pill(n)}<span class="step">${esc(stepOf(n))}</span></div><h2 tabindex="-1">${esc(n.t)}</h2>`;
    h += `<h3>Mathematical definition</h3><div class="eq">${formulaHTML(n.math || n.eq)}</div>`;
    if (n.notation) h += `<p class="note">${esc(n.notation)}</p>`;
    h += `<p>${esc(n.x)}</p>${nodeNames(n)}${catalogue.taskLinks(id)}`;
    if (n.proofPage) h += `<p><a href="${esc(n.proofPage)}" target="_blank" rel="noopener noreferrer">Read the companion Lean proof</a></p>`;
    h += colorLine(n);
    if (n.k === 'logic') h += '<p><a href="status/#theorems">Browse the logical axioms of each theorem</a></p>';
    else if (n.k === 'ax') h += `<p><a href="info/essay.html#${n.id}">Read ${n.code} and its example in the essay</a></p>`;
    if (n.g) h += `<h3>${n.k === 'ci' ? 'What Lean checks' : 'Inputs and scope'}</h3><p class="given">${esc(n.g)}</p>`;
    if (n.mathSteps?.length) {
      h += '<h3>Mathematical steps</h3><ol class="math-steps">' +
        n.mathSteps.map(([label, ref]) =>
          `<li>${githubLink(ref.split(':')[0] + '.lean', window.MAP_STEP_LINES[ref], esc(label))}</li>`).join('') + '</ol>';
    }
    /* where the box stands and its neighbors come before the Lean names, which can run long */
    h += `<h3>Where it stands</h3><p>${esc(chain(n))}</p>`;
    const gray = MODEL?.info[id].grayInputs || [];
    if (gray.length) h += '<h3>Gray results upstream</h3><div class="chips">' +
      gray.map(v => byId[v]).sort(byPlace).map(m => link(m)).join('') + '</div>';
    if (n.k === 'pr' && n.unproved.length) h += `<h3>Required inputs</h3><div class="chips">${n.unproved.map(m => link(m)).join('')}</div>`;
    if (n.k === 'pr' && n.unprovedSome.length) h += `<h3>Inputs on other proofs or routes</h3><div class="chips">${n.unprovedSome.map(m => link(m)).join('')}</div>`;
    const foundations = MODEL?.info[id].leanAxioms || [];
    if (n.k === 'pr' && foundations.length) h += `<h3>Physics axioms in the dependency graph</h3><div class="chips">${foundations.map(v => link(byId[v])).join('')}</div>`;
    if (n.unnamed) h += `<h3>Physics axioms under other names</h3><div class="chips">${n.unnamed.laws.map(v => link(byId[v])).join('')}</div>`;
    const constants = MODEL?.info[id].constants || [];
    if (n.k === 'pr' && constants.length) h += `<h3>Constants used in Lean</h3><div class="chips">${constants.map(v => link(byId[v])).join('')}</div>`;
    const other = new Set((MODEL?.up[id] || []).filter(e => e.otherProof).map(e => e.from));
    const mainInputs = ups.filter(e => !other.has(e.from));
    if (mainInputs.length) h += `<h3>${n.alternatives ? 'Either proof suffices' : 'Rests on'}</h3><div class="chips">${mainInputs.map(e => link(byId[e.from], edgeStyle(e))).join('')}</div>`;
    if (other.size) h += `<h3>Used by other theorems in this box</h3><div class="chips">${ups.filter(e => other.has(e.from)).map(e => link(byId[e.from], edgeStyle(e))).join('')}</div>`;
    if (downs.length) h += `<h3>Leads to</h3><div class="chips">${downs.map(e => link(byId[e.to], edgeStyle(e))).join('')}</div>`;
    const related = catalogue.related.get(id);
    for (const [open, label] of [[false, 'Related results'], [true, 'Open problems']]) {
      const ids = (related || []).filter(v => (byId[v].k === 'op') === open);
      if (ids.length) h += '<h3>' + label + '</h3><div class="chips">' + ids.map(v => link(byId[v])).join('') + '</div>';
    }
    if (ups.length) {
      const dotted = ups.filter(e => e.checked?.dotted).length;
      const notice = dotted ? ' · ' + many(dotted, 'dotted arrow', 'dotted arrows') : '';
      h += '<details class="evidence"><summary>Check the incoming arrows' + notice + '</summary><ul>' + ups.map(evidence).join('') + '</ul></details>';
    }
    const names = (n.lean || []).length;
    const audit = window.MAP_STATUS?.proofAudit?.results?.[id];
    if (names || n.targetRef) h += '<h3>' + (!n.targetRef ? 'In Lean' : n.complete ? 'Statement in Lean' : 'Condition in Lean') + '</h3>';
    if (audit && MODEL) {
      const logical = window.MapModel.STANDARD.filter((_, i) => audit.logical & (1 << i));
      const deps = logical.length ? new Intl.ListFormat('en').format(logical.map(a => `<code>${a}</code>`)) : 'no logical axioms';
      h += `<p class="note">This proof uses ${deps}.</p>`;
    }
    if (names || n.targetRef) h += `<div class="lean">${leanList(n)}</div>`;
    if (names) h += `<p class="note"><a href="#theorems/${id}">Find theorems nearest this box</a></p>`;
    if (n.src?.length || n.srcNote) h += `<h3>In the literature</h3>${sourceList(n)}`;
    panel.innerHTML = h; scroller.scrollTop = 0; math(panel); markWide();
    shownId = id; scroller.classList.toggle('pinned', id === pinned);
  }
  const count = { standard: 0, solved: 0, strict: 0, pr: 0, as: 0, ci: 0, op: 0 };
  NODES.forEach(n => { const kind = displayKind(n); count[kind] = (count[kind] || 0) + 1; });
  const proofCount = L.edges.filter(e => e.style === 'proof').length;
  const premiseCount = L.edges.filter(e => e.style === 'checked-input').length;
  const line = (dash, color) => `<svg viewBox="0 0 26 10" aria-hidden="true"${color ? ' style="color:var(' + color + ')"' : ''}><path d="M1 5H19" fill="none" stroke="currentColor" stroke-width="1.6"${dash ? ' stroke-dasharray="' + dash + '"' : ''}/><path d="M25 5L18 2V8Z" fill="currentColor"/></svg>`;
  const codeRange = prefix => window.MapIds.codeRange(prefix === 'U' ? NODES.filter(n => n.k === 'op') : NODES, prefix);
  const solved = order.filter(n => displayKind(n) === 'solved');
  const solvedLinks = solved.length ? 'Solved ' +
    solved.map(n => '<a href="#' + n.code + '">' + n.code + '</a>').join(', ') + ' · ' : '';
  function intro() {
    const touch = coarse.matches;
    const use = touch
      ? '<p>Tap a box to read it. Tap again to release it.</p>'
      : '<p>Hover over an arrow to follow it, or over a box to read it. Click a box to keep it open and press <kbd>Esc</kbd> to release it.</p>';
    const zoom = '<p>Choose <b>Jump to…</b> to explore a section and <b>Fit</b> to see the whole map. Drag to move. Zoom in to read the statement, formula and Lean theorems.</p>';
    const find = (touch ? '<p>To find a box, use the search at the top. ' : '<p>To find a box, type in the search field, or press <kbd>/</kbd> first. ') +
      'Enter an M, P or U code to find one box. You can also search by name, explanation, Lean theorem, TODO text or cited author.</p>';
    panel.innerHTML = `<h2 tabindex="-1">How to read the map</h2>
${colorGuide()}
<p>The <a href="status/#theorems">theorem audit</a> lists the exact logical axioms of each named proof, and the physics axioms and constants it refers to by name. Some physics results also assume axioms inside a laboratory record, a model or a joint table, or in weighted form. Their boxes list these too. Results that refer to an experimental condition by name stay off the graph. P58, P63 and P64 spell out such conditions in their statements.</p>
<p>Start at the <a href="#lean-axioms">three Lean axioms</a> at the top. Constants are on the left and physics axioms on the right. Select a result to trace its inputs and consequences.</p>
<p class="work-guide"><a href="status/?results=standard#axioms">Math ${codeRange('M')}</a> · <a href="status/?results=strict#axioms">Physics ${codeRange('P')}</a> · ${solvedLinks}<a href="#research">Unsolved ${codeRange('U')}</a></p>
${catalogue.proofs.length ? `<p class="work-guide"><a href="#proofs">${catalogue.proofs.length} proof tasks</a> · <a href="?color=${colorMode === 'tasks' ? 'status' : 'tasks'}#map">${colorMode === 'tasks' ? 'Restore proof status colors' : 'Show task counts on the graph'}</a></p>` : ''}
${use}
${zoom}
<p><b>All links</b> starts on and shows all ${L.edges.length} arrows. Turn it off to simplify paths between results. Direct links from axioms and constants stay visible.</p>
<h3>The boxes</h3>
<ul class="keylist">
<li><span class="sw ax"></span><span><b>Sources.</b> White boxes mark the Lean axioms ${codeRange('L')}, physics axioms ${codeRange('A')} and numerical inputs ${codeRange('C')}.</span></li>
<li><span class="sw standard"></span><span><b>Math (M).</b> Each proof uses a subset of <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The statement and proof refer to no physics axiom, experimental condition or physical constant.</span></li>
<li><span class="sw strict"></span><span><b>Physics (P).</b> The statement takes a physics axiom as a premise or the result depends on a physical constant. All displayed dependencies are checked.</span></li>
${count.pr ? '<li><span class="sw pr"></span><span><b>Incomplete audit.</b> A result or one of its dependencies is missing checked evidence.</span></li>' : ''}
${count.ci ? '<li><span class="sw ci"></span><span><b>Cited.</b> The literature supplies the full claim. Lean can still verify individual steps and their dependencies.</span></li>' : ''}
<li><span class="sw solved"></span><span><b>Unsolved (U).</b> Red boxes mark the <a href="#unsolved">open questions</a> in <a href="#research">TODO</a>. Solved questions stay in the row with a green border.</span></li>
</ul>
<h3>The arrows</h3>
<ul class="keylist">
<li>${line()}<span><b>Links.</b> Arrows show proof dependencies and sources. A chain can stand in for a direct arrow when it reaches the same input. Related results are reading links only. Open <b>Check the incoming arrows</b> for details.</span></li>
${arrowKinds.has('disjoint') ? `<li>${line('1 3')}<span><b>Break in the chain.</b> Lean checks this step, but it uses a different theorem from at least one adjoining step. Select the destination and open <b>Check the incoming arrows</b> to see which.</span></li>` : ''}
${arrowKinds.has('premise') ? `<li>${line('4 3')}<span><b>Unmatched premise.</b> The map lists an input whose connection to the result still needs verification.</span></li>` : ''}
${arrowKinds.has('cited') ? `<li>${line('4 3')}<span><b>Cited.</b> A citation supplies this link.</span></li>` : ''}
${arrowKinds.has('gap') ? `<li>${line('5 2.5 1.2 2.5', '--gap')}<span><b>No Lean proof yet.</b> Two checked results without a proof linking them, or a link argued in words. The status page counts these arrows as gaps.</span></li>` : ''}
</ul>
${RECENT.length ? `<h3>Recently proved</h3><ul class="recent">${recentList()}</ul>` : ''}
<h3>Search</h3>
${find}
<h3>What remains</h3>
<p>Box colors describe results. Lines describe the connections between them. Select a box and open <b>Check the incoming arrows</b> to see the proof names or the reason for each gap. One verified use links two boxes even when they contain several results.</p>
<h3>The count</h3>
<p class="tally">Of ${count.standard + count.solved + count.strict + count.pr} Lean-checked results, ${count.standard + count.solved} are green, ${count.strict} blue and ${count.pr} gray. The map shows ${proofCount} links to earlier proofs, ${premiseCount} checked premise links and ${L.edges.filter(e => e.style === 'logical').length} links to the Lean axioms.</p>
<h3>The machine</h3>
<p class="note">${esc(LEAN_NOTE)}</p>`;
    scroller.scrollTop = 0; shownId = null;
  }
  /* While a box is pinned, a box passed over with the mouse shows in the panel for a moment. The pinned
     box's panel is kept aside as it was, scrolled and opened, and comes back when the pointer leaves. */
  function show() {
    const id = hovered || pinned;
    if (id && id === shownId) { scroller.classList.toggle('pinned', id === pinned); return; }
    if (pinned && shownId === pinned && id !== pinned) kept = { id: pinned, nodes: [...panel.childNodes], top: scroller.scrollTop };
    if (id && kept && kept.id === id) {
      panel.replaceChildren(...kept.nodes); scroller.scrollTop = kept.top; kept = null;
      shownId = id; scroller.classList.add('pinned'); return;
    }
    if (kept && kept.id !== pinned) kept = null;
    if (id) info(id);
    else { shownId = null; scroller.classList.remove('pinned'); if (searchSet) results(); else intro(); }
  }

  /* ---------- zoom and pan ---------- */
  const view = { k: 1, x: 0, y: 0 }, zoomLevel = $('zoom-level');
  const reduce = window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)') : { matches: false };
  let touched = false, frame = 0, finishTimer = 0;
  /* The hint at the foot of the stage goes once the map is used: zoomed, dragged, or a box opened. */
  function hideHint() { $('stage').classList.add('used'); }
  function used() { touched = true; hideHint(); }
  const box = () => svg.getBoundingClientRect();
  // Leave the bottom of the stage clear for navigation.
  const reserve = () => ({ top: 0, foot: 54 });
  const fitK = (r = box()) => { const m = reserve();
    return Math.max(0.01, Math.min((r.width - 28) / L.W, (r.height - 28 - m.top - m.foot) / L.H)); };
  /* Labels. Up to 100% the type grows with the map, so every box shows its whole designed label at one
     size. Past 100% the type keeps its screen size and a closer box holds more lines: the first sentence,
     the formula and the Lean names. Below READ px on screen a box shows its short name instead, all names
     at one size that fits every box but no more than NAME_MAX px on screen, and none once that falls
     under NAME_MIN px. The axiom tags, and the titles keep a readable screen size. */
  const LABEL = 14.5, READ = 7.5, TAG = 12.5, NAME_MAX = 11, NAME_MIN = 3.6;
  const isFar = k => LABEL * k < READ;
  function lineBudget(k, h) {
    const fs = k >= 1 ? LABEL / k : LABEL, lh = fs * 1.28;
    return { n: Math.max(1, Math.min(12, Math.floor((h - 7) / lh))), fs: fs, lh: lh };
  }
  const TEX_WORD = {
    log: 'log', ln: 'ln', exp: 'exp', sin: 'sin', cos: 'cos', tan: 'tan',
    sqrt: 'sqrt', min: 'min', max: 'max', det: 'det',
    ell: 'ℓ', epsilon: 'ε', varepsilon: 'ε', pi: 'π', hbar: 'ħ',
    times: '×', cdot: '·', circ: '∘',
    le: '≤', ge: '≥', leq: '≤', geq: '≥', neq: '≠', ne: '≠',
    pm: '±', mp: '∓', to: '→', rightarrow: '→', infty: '∞',
    approx: '≈', sim: '∼', equiv: '≡', propto: '∝',
    alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', Delta: 'Δ',
    zeta: 'ζ', eta: 'η', theta: 'θ', iota: 'ι', kappa: 'κ',
    lambda: 'λ', Lambda: 'Λ', mu: 'μ', nu: 'ν', xi: 'ξ',
    rho: 'ρ', sigma: 'σ', Sigma: 'Σ', tau: 'τ',
    phi: 'φ', varphi: 'φ', chi: 'χ', psi: 'ψ', omega: 'ω', Omega: 'Ω',
    partial: '∂', nabla: '∇', quad: ' ', qquad: ' ',
    mathrm: '', text: '', operatorname: '', mathbf: '', mathbb: '', mathcal: '',
    hat: '', bar: '', vec: '', tilde: '', dot: '', ddot: '',
    big: '', Big: '', bigg: '', Bigg: '', left: '', right: '',
    langle: '⟨', rangle: '⟩', sum: 'Σ', prod: 'Π', int: '∫',
    dagger: '†', prime: '′', in: '∈', subset: '⊂',
    ldots: '…', cdots: '…', dots: '…'
  };
  const SUP = { 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹', '+': '⁺', '-': '⁻' };
  const SUB = { 0: '₀', 1: '₁', 2: '₂', 3: '₃', 4: '₄', 5: '₅', 6: '₆', 7: '₇', 8: '₈', 9: '₉', '+': '₊', '-': '₋' };
  function scriptOf(body, map) {
    let out = '';
    for (const ch of body) out += Object.prototype.hasOwnProperty.call(map, ch) ? map[ch] : ch;
    return out;
  }
  function fracBit(p) { return /[+\-*/=<>]/.test(p) ? '(' + p + ')' : p; }
  function plainTex(s) {
    return String(s)
      .replace(/\\\[([\s\S]*?)\\\]/g, ' $1 ')
      .replace(/\\\(([\s\S]*?)\\\)/g, ' $1 ')
      .replace(/\\[,;! ]/g, ' ')
      .replace(/\\t?frac\{([^{}]*)\}\{([^{}]*)\}/g, (_, a, b) => fracBit(a) + '/' + fracBit(b))
      .replace(/\\t?frac\s*(\d)\s*(\d)/g, '$1/$2')
      .replace(/\\(?:text|mathrm|operatorname)\{([^{}]*)\}/g, ' $1 ')
      .replace(/\\([a-zA-Z]+)/g, (m, w) => {
        if (!Object.prototype.hasOwnProperty.call(TEX_WORD, w)) return ' ';
        const v = TEX_WORD[w];
        if (!v) return '';
        return /^[A-Za-z]{2,}$/.test(v) ? ' ' + v + ' ' : v;
      })
      .replace(/\^\{([^{}]*)\}/g, (_, body) => scriptOf(body, SUP))
      .replace(/\^([0-9+\-])/g, (_, ch) => SUP[ch])
      .replace(/_\{([^{}]*)\}/g, (_, body) => scriptOf(body, SUB))
      .replace(/_([0-9+\-])/g, (_, ch) => SUB[ch])
      .replace(/[{}_^$]/g, '')
      .replace(/([^<>=\s])=/g, '$1 =')
      .replace(/=([^<>=\s])/g, '= $1')
      .replace(/([^\s+])\+/g, '$1 +')
      .replace(/\+([^\s+])/g, '+ $1')
      .replace(/\s+([,.;:)])/g, '$1')
      .replace(/([(\[])\s+/g, '$1')
      .replace(/\s+/g, ' ')
      .trim();
  }
  function firstSentence(s) {
    const t = plainTex(s);
    let cut = Math.min(t.length, 240);
    for (let i = 40; i < t.length && i < 220; i++) {
      if (t[i] === '.' && (i + 1 === t.length || t[i + 1] === ' ')) { cut = i + 1; break; }
    }
    return t.slice(0, cut).trim();
  }
  const WEIGHT = { more: '500', eq: 'italic 600', code: '450', 'code fresh': '650', tag: '800', name: '650' };
  const fontOf = (kind, fs) => (WEIGHT[kind] || '600') + ' ' + fs.toFixed(2) + 'px ' + (/code/.test(kind) ? MONO : DISPLAY);
  // The same codes and titles recur at every scale. Bound the cache because
  // paragraph wrapping at high zoom also measures partial lines.
  const widths = new Map();
  function widthOf(t, kind, fs) {
    const font = fontOf(kind, fs), key = font + '\n' + t;
    const cached = widths.get(key);
    if (cached !== undefined) return cached;
    const w = measure(t, font);
    if (widths.size >= 12000) widths.clear();
    widths.set(key, w);
    return w;
  }
  /* End a line with an ellipsis, shortened to fit. */
  function ellipsis(t, kind, fs, width) {
    let s = t.replace(/[\s,;:.…]+$/, '');
    while (s && widthOf(s + '…', kind, fs) > width) s = (s.includes(' ') ? s.slice(0, s.lastIndexOf(' ')) : s.slice(0, -1)).replace(/[\s,;:.]+$/, '');
    return s + '…';
  }
  function wrapWords(text, kind, fs, width) {
    const words = text.split(' ').filter(Boolean), out = [];
    let cur = '';
    words.forEach(w => {
      const next = cur ? cur + ' ' + w : w;
      if (cur && widthOf(next, kind, fs) > width) { out.push(cur); cur = w; }
      else cur = next;
    });
    if (cur) out.push(cur);
    return out.map(t => widthOf(t, kind, fs) > width ? ellipsis(t, kind, fs, width) : t);
  }
  /* The lines added below the label as a box comes closer. A text that does not fit whole is shown only
     if three or more of its lines fit; it then ends with an ellipsis and nothing comes after it.
     A Lean name that does not fit is left out. */
  function extraLines(n, slots, width, fs) {
    const out = [], bits = [];
    const fresh = new Set(RECENT.filter(r => r.id === n.id).map(r => r.name));
    const names = (n.lean || []).map(ref => ref.slice(ref.indexOf(':') + 1));
    names.filter(nm => fresh.has(nm)).forEach(nm => bits.push({ t: nm, k: 'code fresh', wrap: false }));
    const sen = firstSentence(n.x);
    if (sen && sen.toLowerCase() !== plainTex(n.t).toLowerCase()) bits.push({ t: sen, k: 'more', wrap: true });
    const eq = n.eq ? plainTex(n.eq) : '';
    if (eq) bits.push({ t: eq, k: 'eq', wrap: true });
    names.filter(nm => !fresh.has(nm)).slice(0, 3).forEach(nm => bits.push({ t: nm, k: 'code', wrap: false }));
    for (const bit of bits) {
      const room = slots - out.length;
      if (room <= 0) break;
      if (!bit.wrap) { if (widthOf(bit.t, bit.k, fs) <= width) out.push({ t: bit.t, k: bit.k, fs: fs }); continue; }
      const lines = wrapWords(bit.t, bit.k, fs, width);
      if (lines.length > room) {
        if (room < 3) continue;
        lines.length = room;
        lines[room - 1] = ellipsis(lines[room - 1], bit.k, fs, width);
        lines.forEach(t => out.push({ t: t, k: bit.k, fs: fs }));
        break;
      }
      lines.forEach(t => out.push({ t: t, k: bit.k, fs: fs }));
    }
    return out;
  }
  function boxWidth(n) { return n._box.w - 28; }
  /* The rows of a box at zoom k. The designed lines always go together: if one is too wide, all of them
     shrink to the size that fits, so a label is never cut to its first words. */
  function rowsFor(n, k) {
    const b = n._box, width = boxWidth(n);
    if (!n._claim) {
      n._claim = n.l.split('|').map(s => s.trim()).filter(Boolean);
      if (b.openCode) n._claim.unshift(b.openCode);
      else if (n.k === 'pr' && numbered(n)) n._claim.unshift(n.code);
    }
    const claim = n._claim;
    if (isFar(k)) {
      if (numbered(n)) {
        const title = n.n || claim.slice(1).join(' ');
        const fsTitle = Math.min(20, (b.w - 22) / (widthOf(title, '', 100) / 100));
        if (fsTitle * k >= 8) {
          return [{ t: claim[0], k: 'tag', fs: 20 }, { t: title, k: '', fs: fsTitle }];
        }
        // The shorter proof boxes need room for up to four characters at Fit.
        const fs = Math.min(TAG / k, b.h * (n.k === 'pr' && !n.solved ? 0.8 : 0.68),
          (b.w - 10) * 100 / widthOf(claim[0], 'tag', 100));
        return [{ t: claim[0], k: 'tag', fs }];
      }
      const fs = Math.min(nameSize(), NAME_MAX / k);
      if (!n.n || fs * k < NAME_MIN) return [];
      return window.MapLayout.nameLines(nameFitOf(n), fs).map(t => ({ t: t, k: 'name', fs: fs, lh: fs * window.MapLayout.NAME.LH }));
    }
    const budget = lineBudget(k, b.h), tag = numbered(n) ? 'tag' : '';
    const widest = Math.max(...claim.map((t, j) => widthOf(t, j ? '' : tag, budget.fs)));
    const fs = Math.min(budget.fs, budget.fs * width / widest, (b.h - 5) / (1.28 * claim.length));
    const rows = claim.map((t, j) => ({ t: t, k: j ? '' : tag, fs: fs }));
    const slots = budget.n - claim.length;
    return slots > 0 ? rows.concat(extraLines(n, slots, width, budget.fs)) : rows;
  }
  /* Every short name is drawn at one size, the largest at which all of them fit, so the far map reads
     evenly and a zoom shows either every name or none. Both are measured once the fonts are in. */
  let sharedName = 0;
  const nameFitOf = n => n._name || (n._name = window.MapLayout.nameFit(n.n, t => widthOf(t, 'name', 100) / 100, n.k));
  const nameSize = () => sharedName || (sharedName = Math.min(...NODES.filter(n => n.n).map(n => nameFitOf(n).fs)));
  /* Rows centered as a block on the box, by the middle of their capitals. */
  function layoutRows(n, rows) {
    const g = n._copy, b = n._box;
    let count = 0;
    const lhOf = row => row.lh || row.fs * 1.28;
    const block = rows.reduce((sum, row) => sum + lhOf(row), 0);
    let top = b.y + (b.h - block) / 2;
    const maxY = b.y + b.h - 3;
    rows.forEach(row => {
      const y = top + lhOf(row) / 2 + row.fs * 0.35;
      top += lhOf(row);
      if (y > maxY) return;
      const cls = 'line' + (row.k ? ' ' + row.k : ''), size = row.fs.toFixed(2) + 'px';
      const baseline = y.toFixed(2);
      let text = g.children[count++];
      if (!text) {
        text = el('text', { x: b.cx, y: baseline, class: cls }, row.t);
        text.style.fontSize = size;
        g.appendChild(text);
      } else {
        if (text.textContent !== row.t) text.textContent = row.t;
        if (text.getAttribute('class') !== cls) text.setAttribute('class', cls);
        if (text.getAttribute('y') !== baseline) text.setAttribute('y', baseline);
        if (text._size !== size) text.style.fontSize = size;
      }
      text._size = size;
    });
    while (g.childElementCount > count) g.lastChild.remove();
  }
  function paintDetail(r) {
    const k = view.k, far = isFar(k);
    // At reading size the designed lines don't change until zoom passes 100%.
    const key = !far && k <= 1 ? 1 : k;
    const left = (-view.x - 64) / k, right = (r.width - view.x + 64) / k;
    const top = (-view.y - 64) / k, bottom = (r.height - view.y + 64) / k;
    for (const n of NODES) {
      if (n._detailKey === key) continue;
      const b = n._box;
      if (b.x > right || b.x + b.w < left || b.y > bottom || b.y + b.h < top) continue;
      layoutRows(n, rowsFor(n, k));
      n._detailKey = key;
    }
  }
  let drawnScale;
  function apply(r = box()) {
    traceEdge(null);
    const k = view.k;
    world.setAttribute('transform', `translate(${view.x.toFixed(2)} ${view.y.toFixed(2)}) scale(${k.toFixed(4)})`);
    if (drawnScale !== k) {
      drawnScale = k;
      // Only arrows use this variable. Their stroke and head scales are
      // constant above 72%, so panning and close zooms need no restyle.
      const scale = Math.min(k, 0.72).toFixed(3);
      if (gEdge.style.getPropertyValue('--k') !== scale) gEdge.style.setProperty('--k', scale);
      const far = isFar(k), lod = far ? '0' : String(lineBudget(k, G.NODEH).n);
      if (world.dataset.lod !== lod) world.dataset.lod = lod;
      world.classList.toggle('overview', far && nameSize() * k < NAME_MIN);
      headings.forEach(h => {
        const fs = Math.min(h.maxSize, clamp(64 * k, 13, 23) / k);
        h.text.style.fontSize = fs.toFixed(1) + 'px';
        h.text.style.strokeWidth = (fs * 0.22).toFixed(1) + 'px';
      });
      zoomLevel.textContent = Math.round(k * 100) + '%';
    }
    paintDetail(r);
    placeTip();
  }
  /* A small name tag above a box, for when the map is too small to read: at the pointer, or on the box
     a finger picked. */
  const tip = $('tip');
  let tapped = false;
  function placeTip() {
    const id = hovered || (tapped && pinned);
    if (!id || !isFar(view.k)) { tip.hidden = true; return; }
    const b = L.byId[id];
    showTip(byId[id].t, b.cx * view.k + view.x, b.y * view.k + view.y - 8, (b.y + b.h) * view.k + view.y + 8);
  }
  function showTip(label, x, above, below) {
    tip.textContent = label;
    tip.classList.toggle('below', above < 44);
    tip.hidden = false;
    const half = tip.offsetWidth / 2 + 6;
    tip.style.left = clamp(x, half, Math.max(half, box().width - half)) + 'px';
    tip.style.top = (above < 44 ? below : above) + 'px';
  }
  function hold(r = box()) {
    const w = L.W * view.k, h = L.H * view.k, m = 90;
    view.x = clamp(view.x, m - w, r.width - m); view.y = clamp(view.y, m - h, r.height - m);
  }
  // Trackpads can deliver several wheel or pointer events before a paint.
  // Accumulate the full transform in view and commit it once per frame.
  let pending = 0, measured = null, motionTimer = 0;
  function inputRect() { return measured || (measured = box()); }
  function flushView() {
    const r = measured;
    pending = 0; measured = null;
    if (r) apply(r);
  }
  function endMotion() {
    clearTimeout(motionTimer);
    motionTimer = 0;
    svg.classList.remove('moving');
    // A browser can suspend animation frames while still delivering input.
    // Commit the final position even if it skipped the scheduled paint.
    if (pending) { cancelAnimationFrame(pending); flushView(); }
  }
  function scheduleView() {
    if (pending) return;
    if (!motionTimer) {
      svg.classList.add('moving');
      if (hovered) hover(null);
    }
    clearTimeout(motionTimer);
    motionTimer = setTimeout(endMotion, 100);
    used();
    pending = requestAnimationFrame(flushView);
  }
  function cancelInput() {
    if (pending) cancelAnimationFrame(pending);
    pending = 0; measured = null;
    if (motionTimer) endMotion();
  }
  function stopAnimation() {
    cancelAnimationFrame(frame);
    clearTimeout(finishTimer);
    frame = finishTimer = 0;
  }
  function go(t, animate) {
    cancelInput();
    stopAnimation();
    const r = box();
    if (!animate || reduce.matches || document.hidden) {
      Object.assign(view, t); hold(r); apply(r); return;
    }
    const s = { k: view.k, x: view.x, y: view.y }, t0 = performance.now();
    finishTimer = setTimeout(() => {
      stopAnimation();
      Object.assign(view, t); apply(r);
    }, 350);
    (function step(now) {
      const u = clamp((now - t0) / 300, 0, 1), q = u < 0.5 ? 2 * u * u : 1 - Math.pow(-2 * u + 2, 2) / 2;
      view.k = s.k + (t.k - s.k) * q; view.x = s.x + (t.x - s.x) * q; view.y = s.y + (t.y - s.y) * q;
      apply(r);
      if (u < 1) frame = requestAnimationFrame(step);
      else stopAnimation();
    })(t0);
  }
  function fit(animate) {
    const r = box(), k = fitK(r), m = reserve();
    // Stay fitted across rotations and changes to the info panel until a gesture.
    touched = false;
    go({ k, x: (r.width - L.W * k) / 2, y: m.top + (r.height - m.top - m.foot - L.H * k) / 2 }, animate);
  }
  function zoomAt(px, py, f, continuous = false) {
    stopAnimation();
    const r = inputRect(), k = clamp(view.k * f, fitK(r) * 0.7, 3);
    const wx = (px - view.x) / view.k, wy = (py - view.y) / view.k;
    view.k = k; view.x = px - wx * k; view.y = py - wy * k;
    hold(r);
    if (continuous) scheduleView();
    else { cancelInput(); used(); apply(r); }
  }
  function zoomBy(f) { const r = inputRect(); zoomAt(r.width / 2, r.height / 2, f); }
  /* Center a box. Near an edge of the map, such as the first row, the map's edge stays
     at the side of the stage instead of leaving an empty band. */
  function center(id, animate) {
    const r = box(), b = L.byId[id], m = 16;
    const k = Math.min((r.width - 2 * m) / b.w, clamp(Math.max(view.k, 0.95), 0.2, 1.25));
    let x = r.width / 2 - b.cx * k, y = r.height / 2 - b.cy * k;
    if (L.W * k > r.width - 2 * m) x = clamp(x, r.width - m - L.W * k, m);
    if (L.H * k > r.height - 2 * m) y = clamp(y, r.height - m - L.H * k, m);
    touched = true;
    go({ k: k, x: x, y: y }, animate);
  }
  function seen(id) {
    const r = box(), b = L.byId[id], x = b.cx * view.k + view.x, y = b.cy * view.k + view.y;
    return x > 60 && x < r.width - 60 && y > 40 && y < r.height - 40;
  }

  svg.addEventListener('wheel', e => {
    e.preventDefault();
    const r = inputRect(), f = Math.exp(-e.deltaY * (e.ctrlKey ? 0.012 : e.deltaMode ? 0.05 : 0.0017));
    zoomAt(e.clientX - r.left, e.clientY - r.top, f, true);
  }, { passive: false });
  svg.addEventListener('dblclick', e => { const r = inputRect(); zoomAt(e.clientX - r.left, e.clientY - r.top, 1.6); });

  const ptrs = new Map();
  let drag = null, moved = false, pinch = null;
  let pointerKind = 'mouse';
  gEdge.addEventListener('pointermove', e => {
    if (e.pointerType !== 'mouse' || drag || motionTimer) return;
    const edge = L.edges[e.target.dataset.edge];
    if (!edge || edge === traced) return;
    traceEdge(edge);
    if (isFar(view.k)) {
      const r = box(), short = n => (n.n || n.l.split('|')[0]).replaceAll('\u00ad', '');
      showTip(short(byId[edge.from]) + ' → ' + short(byId[edge.to]),
        e.clientX - r.left, e.clientY - r.top - 14, e.clientY - r.top + 14);
    }
  });
  gEdge.addEventListener('pointerleave', () => traceEdge(null));
  svg.addEventListener('pointerdown', e => {
    traceEdge(null);
    pointerKind = e.pointerType || 'mouse';
    ptrs.set(e.pointerId, [e.clientX, e.clientY]);
    stopAnimation();
    if (ptrs.size === 1) { drag = { px: e.clientX, py: e.clientY, x: view.x, y: view.y }; moved = false; }
    pinch = null;
  });
  svg.addEventListener('pointermove', e => {
    if (!ptrs.has(e.pointerId)) return;
    ptrs.set(e.pointerId, [e.clientX, e.clientY]);
    if (ptrs.size === 2) {
      const pq = [...ptrs.values()], r = measured || box();
      const d = Math.hypot(pq[0][0] - pq[1][0], pq[0][1] - pq[1][1]) || 1;
      const mx = (pq[0][0] + pq[1][0]) / 2 - r.left, my = (pq[0][1] + pq[1][1]) / 2 - r.top;
      if (pinch) { view.x += mx - pinch.mx; view.y += my - pinch.my; zoomAt(mx, my, d / pinch.d, true); }
      pinch = { d: d, mx: mx, my: my }; moved = true;
    } else if (drag) {
      const dx = e.clientX - drag.px, dy = e.clientY - drag.py;
      if (!moved && Math.hypot(dx, dy) > 4) {
        moved = true; svg.classList.add('grabbing');
        try { svg.setPointerCapture(e.pointerId); } catch (err) { /* not capturable */ }
      }
      if (moved) { view.x = drag.x + dx; view.y = drag.y + dy; hold(inputRect()); scheduleView(); }
    }
  });
  function lift(e) {
    ptrs.delete(e.pointerId); pinch = null;
    if (ptrs.size === 1) { const p = [...ptrs.values()][0]; drag = { px: p[0], py: p[1], x: view.x, y: view.y }; }
    if (!ptrs.size) { drag = null; svg.classList.remove('grabbing'); }
  }
  svg.addEventListener('pointerup', lift);
  svg.addEventListener('pointercancel', lift);
  /* At far zoom a finger may land beside a small box: take the nearest box within 22px of the tap. */
  function nearBox(e) {
    const r = box(), wx = (e.clientX - r.left - view.x) / view.k, wy = (e.clientY - r.top - view.y) / view.k;
    let best = null, d = 22 / view.k;
    NODES.forEach(n => {
      const b = L.byId[n.id], dd = Math.hypot(Math.max(0, b.x - wx, wx - b.x - b.w), Math.max(0, b.y - wy, wy - b.y - b.h));
      if (dd < d) { d = dd; best = n.id; }
    });
    return best;
  }
  svg.addEventListener('click', e => {
    if (moved) { moved = false; return; }
    const g = e.target.closest ? e.target.closest('.node') : null;
    if (g && e.target.closest('.task-count')) { location.hash = 'proofs/' + g.dataset.id; return; }
    if (g && e.target.closest('.questions')) { location.hash = 'research/' + g.dataset.id; return; }
    const touch = pointerKind !== 'mouse';
    /* the near-tap fallback only at far zoom, where boxes are smaller than a finger; closer in, a tap
       on the background between boxes clears the selection */
    const id = g ? g.dataset.id : (touch && isFar(view.k)) ? nearBox(e) : null;
    toggleNode(id);
    tapped = touch && !compact.matches && !!pinned;
    placeTip();
  });

  /* ---------- hover, pin, keyboard ---------- */
  function hover(id) { if (hovered === id) return; hovered = id; paint(); show(); }
  /* A box the reader opens is a step in the browser's history, so Back returns to the box before. */
  function setHash(id, push) {
    if (!id) id = !list.hidden ? 'list' : 'map';
    const same = (location.hash || '').slice(1) === (id || '');
    try {
      const url = id ? '#' + id : location.pathname + location.search;
      if (push && !same) history.pushState(null, '', url); else history.replaceState(null, '', url);
    }
    catch (err) { try { location.hash = id || ''; } catch (err2) { /* the hash is optional */ } }
  }
  const panelStatus = $('panel-status');
  function toggleNode(id) {
    if (id && id === pinned && compact.matches && !main.classList.contains('info-open')) {
      setInfo(true);
      return;
    }
    pin(id === pinned ? null : id, { push: true });
  }
  function pin(id, opts) {
    pinned = id; hovered = null; tapped = false; kept = null;
    setInfo(!!id);
    if (id) { kindFilter = null; keys(); hideHint(); }
    paint(); show(); setHash(id, opts && opts.push);
    panelStatus.textContent = id ? byId[id].t + '. ' + KIND[displayKind(byId[id])] + '. Its details are in the panel.' : '';
    if (id && opts && opts.center) center(id, true);
  }
  /* Focus moves to the new heading of the panel, so a keyboard reader stays in the panel. */
  function focusHead() { const h = panel.querySelector('h2'); if (h) h.focus({ preventScroll: true }); }
  /* Focus returns to a box without opening it in the panel, as a keyboard focus would. */
  let quiet = false;
  function focusNode(id) { if (!nodeEl[id]) return; quiet = true; nodeEl[id].focus({ preventScroll: true }); quiet = false; }
  function unpin() {
    const was = pinned;
    if (!was) return;
    pin(null, { push: true });
    focusNode(was);
  }
  // A hash change can place a different box under a stationary pointer.
  // Wait for actual movement before replacing the selected result's panel.
  gNode.addEventListener('pointermove', e => {
    if (e.pointerType !== 'mouse' || motionTimer || (drag && moved)) return;
    const g = e.target.closest('.node'); if (g) hover(g.dataset.id);
  });
  gNode.addEventListener('pointerout', e => {
    if (e.pointerType !== 'mouse') return;
    const g = e.target.closest('.node');
    if (g && !(e.relatedTarget && g.contains(e.relatedTarget))) hover(null);
  });
  /* Focus is followed on the stage, an HTML element: a focus listener on an SVG group would make the
     group itself a tab stop in Chrome. */
  const stage = $('stage');
  stage.addEventListener('focusin', e => {
    const g = e.target.closest ? e.target.closest('.node') : null; if (!g) return;
    order.forEach(n => nodeEl[n.id].setAttribute('tabindex', n.id === g.dataset.id ? 0 : -1));
    let keyboard = false;
    try { keyboard = g.matches(':focus-visible'); } catch (err) { keyboard = true; }
    if (keyboard && !quiet) { hover(g.dataset.id); if (!seen(g.dataset.id)) center(g.dataset.id, true); }
  });
  stage.addEventListener('focusout', e => { if (e.target.closest && e.target.closest('.node')) hover(null); });
  function nearest(id, dx, dy) {
    const a = L.byId[id]; let best = null, score = Infinity;
    NODES.forEach(n => {
      if (n.id === id) return;
      const b = L.byId[n.id], ex = b.cx - a.cx, ey = b.cy - a.cy, along = ex * dx + ey * dy;
      if (along <= 4) return;
      const s = along + (Math.abs(ex * dy) + Math.abs(ey * dx)) * 2.2;
      if (s < score) { score = s; best = n.id; }
    });
    return best;
  }
  const ARROW = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] };
  svg.addEventListener('keydown', e => {
    const g = e.target.closest ? e.target.closest('.node') : null, k = e.key;
    if (k === '+' || k === '=') { zoomBy(1.3); return; }
    if (k === '-' || k === '_') { zoomBy(1 / 1.3); return; }
    if (k === '0') { fit(true); return; }
    if (!g) return;
    const id = g.dataset.id;
    if (k === 'Enter' || k === ' ') { e.preventDefault(); toggleNode(id); hover(id); }
    else if (k === 'Escape') pin(null, { push: true });
    else if (ARROW[k]) { const t = nearest(id, ARROW[k][0], ARROW[k][1]); if (t) { e.preventDefault(); nodeEl[t].focus(); } }
  });
  panel.addEventListener('click', e => {
    const b = e.target.closest('[data-go]');
    if (b) { pin(b.dataset.go, { center: true, push: true }); focusHead(); }
  });
  // Closing the mobile inspector leaves the highlighted path and its URL intact.
  const compact = window.matchMedia('(max-width: 860px), (max-width: 1000px) and (max-height: 500px) and (orientation: landscape)');
  const infoBtn = $('panel-toggle'), closeBtn = $('panel-close');
  function setInfo(open) {
    main.classList.toggle('info-open', open);
    infoBtn.setAttribute('aria-expanded', String(open));
    infoBtn.setAttribute('aria-label', open ? 'Hide info' : 'Show info');
    if (!open) { tapped = false; tip.hidden = true; }
  }
  infoBtn.addEventListener('click', () => {
    closeHeader();
    setInfo(!main.classList.contains('info-open'));
  });
  closeBtn.addEventListener('click', () => {
    if (!compact.matches) { unpin(); return; }
    setInfo(false);
    infoBtn.focus({ preventScroll: true });
  });
  /* On a phone the panel can take most of the height, to read, and give it back to the map. */
  const tallBtn = $('panel-tall');
  tallBtn.addEventListener('click', () => {
    const tall = $('main').classList.toggle('tall');
    tallBtn.setAttribute('aria-expanded', String(tall));
    tallBtn.setAttribute('aria-label', tall ? 'Make the panel shorter' : 'Make the panel taller');
  });
  /* Escape lets go of the pinned box from anywhere but a field; on the map the map's own key does it. */
  document.addEventListener('keydown', e => {
    if (main.hidden || e.key !== 'Escape' || e.defaultPrevented) return;
    if (compact.matches && head.classList.contains('menu-open')) {
      closeHeader(); menuBtn.focus(); return;
    }
    const t = e.target;
    if (t && (t.tagName === 'INPUT' || t.tagName === 'SELECT' || t.tagName === 'TEXTAREA' || svg.contains(t))) return;
    if (compact.matches && main.classList.contains('info-open')) { closeBtn.click(); return; }
    unpin();
  });

  /* ---------- key, zoom buttons, views ---------- */
  const chips = [...document.querySelectorAll('.chip[data-kind]')];
  function keys() { chips.forEach(c => c.setAttribute('aria-pressed', String(c.dataset.kind === kindFilter))); }
  chips.forEach(c => {
    const size = c.dataset.kind === 'ax' ? NODES.filter(startingPoint).length : count[c.dataset.kind];
    c.querySelector('b').textContent = size || 0;
    c.hidden = !size && c.dataset.kind !== 'standard';
    c.disabled = !size;
    c.addEventListener('click', () => {
      if (compact.matches) closeHeader();
      if (c.dataset.kind === 'op') {
        location.hash = kindFilter === 'op' ? 'map' : 'unsolved';
        return;
      }
      kindFilter = kindFilter === c.dataset.kind ? null : c.dataset.kind;
      dropSearch();
      pinned = null; hovered = null; setInfo(false); keys(); paint(); show(); setView('map'); setHash('map');
    });
  });
  /* The legend scrolls when even its smallest form does not fit; a fade marks the edge that has more. */
  const keysEl = document.querySelector('.keys');
  function keyFade() {
    const more = keysEl.scrollWidth - keysEl.clientWidth;
    keysEl.classList.toggle('more-l', more > 1 && keysEl.scrollLeft > 1);
    keysEl.classList.toggle('more-r', more > 1 && keysEl.scrollLeft < more - 1);
  }
  keysEl.addEventListener('scroll', keyFade, { passive: true });
  if (window.ResizeObserver) new ResizeObserver(keyFade).observe(keysEl);
  if (document.fonts) document.fonts.ready.then(keyFade);
  keyFade();
  /* Where the arrow key does not fit in the bar, its button opens it under the button, inside the window.
     Escape closes it and nothing else, so a pinned box stays pinned. */
  const akey = $('akey'), akeyPop = $('akey-pop');
  if (akeyPop && akeyPop.showPopover) {
    const placePop = w => {
      const b = akey.getBoundingClientRect();
      akeyPop.style.left = Math.max(8, Math.min(b.left, innerWidth - 8 - w)) + 'px';
      akeyPop.style.top = Math.round(b.bottom + 6) + 'px';
    };
    akeyPop.addEventListener('beforetoggle', e => { if (e.newState === 'open') placePop(Math.min(368, innerWidth - 16)); });
    akeyPop.addEventListener('toggle', e => {
      const open = e.newState === 'open';
      akey.classList.toggle('on', open);
      if (open) placePop(akeyPop.offsetWidth);
    });
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape' && akeyPop.matches(':popover-open')) { e.preventDefault(); akeyPop.hidePopover(); akey.focus(); }
    }, true);
    addEventListener('resize', () => { if (akeyPop.matches(':popover-open')) akeyPop.hidePopover(); });
  } else if (akey) akey.remove();
  topic.addEventListener('change', () => {
    const region = [...sources, ...regions].find(r => r.name === topic.value);
    if (!region) return;
    topic.value = '';
    used();
    dropSearch();
    kindFilter = null; keys();
    pin(null, { push: !!pinned });
    frameBoxes(region.boxes);
  });
  function frameBoxes(boxes, animate = true) {
    const r = box(), h = r.height - reserve().foot, width = r.width - 40;
    let left = Math.min(...boxes.map(b => b.x)), right = Math.max(...boxes.map(b => b.x + b.w));
    const top = Math.min(...boxes.map(b => b.y)), bottom = Math.max(...boxes.map(b => b.y + b.h));
    // Fit the whole row when its codes are readable. On narrow screens
    // keep the heading and the physics and math results beside it in view.
    const subject = boxes.find(b => b.ids && !b.openKind);
    if (subject) {
      const row = L.rows[subject.r];
      const before = row.findLast(b => b.cx < subject.cx) || subject;
      const after = row.find(b => b.cx > subject.cx) || subject;
      const end = after.x + after.w;
      const span = clamp(width * G.NODEH / TAG, end - before.x, right - left);
      left = clamp((left + right - span) / 2, end - span, before.x);
      right = left + span;
    }
    const minZoom = boxes.some(b => b.ids || b.side != null) ? 0 : (NAME_MIN + 1) / nameSize();
    const k = clamp(Math.min(width / (right - left), (h - 40) / (bottom - top)), minZoom, 1);
    go({ k, x: (r.width - k * (left + right)) / 2, y: (h - k * (top + bottom)) / 2 }, animate);
  }
  const allLinks = $('all-links');
  allLinks.addEventListener('click', () => {
    traceEdge(null);
    const all = world.classList.toggle('all-links');
    allLinks.setAttribute('aria-pressed', String(all));
  });
  $('zoom-in').addEventListener('click', () => zoomBy(1.35));
  $('zoom-out').addEventListener('click', () => zoomBy(1 / 1.35));
  $('zoom-fit').addEventListener('click', () => { hideHint(); fit(true); });

  const main = $('main'), list = $('list'), listIn = $('list-in');
  let listBuilt = false;
  function buildList() {
    const groups = [['op', KIND.op], ['solved', 'Solved questions'],
      ['ci', 'Cited results'], ['as', 'Assumed'], ['pr', KIND.pr],
      ['strict', KIND.strict], ['standard', KIND.standard], ['constant', 'Numerical inputs'], ['ax', 'Physics axioms'], ['logic', 'Math axioms']];
    listIn.innerHTML = '<p class="found" id="found" hidden></p>' + groups.map(gr => {
      const items = order.filter(n => displayKind(n) === gr[0]);
      return `<section data-n="${items.length}"><h2><span class="sw ${gr[0]}"></span><span>${gr[1]} <span class="n">(${items.length})</span></span></h2>` + items.map(n =>
        `<article class="item" data-id="${n.id}"><div class="meta">${pill(n)}<span class="step">${esc(stepOf(n))}</span></div><h3>${esc(n.t)}</h3><p>${esc(n.x)}</p>` +
        (n.g ? `<p class="given">${esc(n.g)}</p>` : '') + (n.k === 'pr' ? `<p class="note">${esc(chain(n))}</p>` : '') +
        `${catalogue.taskLinks(n.id)}<button type="button" class="show" data-go="${n.id}">Show on the map</button></article>`).join('') + '</section>';
    }).join('');
    math(listIn); listBuilt = true; filterList();
  }
  function filterList() {
    if (!listBuilt) return;
    listIn.querySelectorAll('section').forEach(sec => {
      let shown = 0;
      sec.querySelectorAll('.item').forEach(a => { a.hidden = !!searchSet && !searchSet.has(a.dataset.id); if (!a.hidden) shown++; });
      sec.hidden = !shown;
      sec.querySelector('.n').textContent = searchSet ? `(${shown} of ${sec.dataset.n})` : `(${sec.dataset.n})`;
    });
    const found = $('found');
    found.hidden = !searchSet; found.textContent = searchSet ? tally() : '';
  }
  const atlas = $('atlas'), directory = $('catalogue');
  function setView(v, target = '', fromRoute = false) {
    const isList = v === 'list', isMap = v === 'map';
    if (isList && !listBuilt) buildList();
    if (!isMap) { closeHits(); cancelInput(); stopAnimation(); }
    main.hidden = !isMap;
    updateHeader();
    list.hidden = !isList;
    atlas.hidden = v !== 'overview';
    directory.hidden = !['theorems', 'research', 'proofs'].includes(v);
    $('bar').hidden = !isMap && !isList;
    document.body.classList.toggle('listing', isList);
    for (const a of document.querySelectorAll('.views a')) {
      if (a.id === 'view-' + v) a.setAttribute('aria-current', 'page');
      else a.removeAttribute('aria-current');
    }
    if (!atlas.hidden) catalogue.overview();
    if (!directory.hidden) catalogue.catalogue(v, target);
    if (isMap && !fromRoute && !touched) fit(false);
  }
  list.addEventListener('click', e => {
    const b = e.target.closest('[data-go]'); if (!b) return;
    setView('map'); pin(b.dataset.go, { push: true }); center(b.dataset.go, false); focusNode(b.dataset.go);
  });

  /* ---------- search ---------- */
  const qIn = $('q'), hitsEl = $('hits'), qClear = $('q-clear'), qStatus = $('q-status'), searchBox = $('search'), bar = $('bar');
  const head = document.querySelector('.map-head'), menuBtn = $('map-menu'), searchBtn = $('map-search');
  head.querySelector('.views').id = 'map-nav';
  function closeHeader() {
    head.classList.remove('menu-open');
    menuBtn.setAttribute('aria-expanded', 'false');
    if (searchBtn.getAttribute('aria-expanded') === 'true' ||
        (compact.matches && !main.hidden && bar.classList.contains('searching'))) {
      searchBtn.setAttribute('aria-expanded', 'false');
      qIn.blur(); closeHits(); bar.classList.remove('searching');
    }
  }
  function updateHeader() {
    closeHeader();
    document.body.classList.toggle('compact-map', compact.matches && !main.hidden);
    closeBtn.setAttribute('aria-label', compact.matches ? 'Hide info' : 'Close this box');
  }
  compact.addEventListener('change', updateHeader);
  menuBtn.addEventListener('click', () => {
    const open = !head.classList.contains('menu-open');
    closeHeader();
    head.classList.toggle('menu-open', open);
    menuBtn.setAttribute('aria-expanded', String(open));
  });
  searchBtn.addEventListener('click', () => {
    if (bar.classList.contains('searching')) closeHeader();
    else openSearch();
  });
  head.addEventListener('click', e => {
    if (compact.matches && (e.target === head || e.target.closest('a'))) closeHeader();
  });
  main.addEventListener('pointerdown', () => {
    if (compact.matches && bar.classList.contains('searching')) closeHeader();
  });
  const coarse = window.matchMedia ? window.matchMedia('(pointer: coarse)') : { matches: false };
  if (coarse.matches) document.querySelector('.hint').textContent = 'Pinch to zoom. Drag to move.';
  const TEX = /\\\(.+?\\\)/g, MAXHITS = 12;
  /* lower case, no accents, straight quotes. The result is as long as the input, so places agree. */
  function fold(s) {
    let out = '';
    for (let i = 0; i < s.length; i++) {
      const ch = s[i];
      if (ch < '\u0080') { out += ch.toLowerCase(); continue; }
      if (ch === '’' || ch === '‘') { out += "'"; continue; }
      const d = ch.normalize('NFD')[0].toLowerCase();
      out += d.length === 1 ? d : ch;
    }
    return out;
  }
  const index = NODES.map(n => ({
    tasks: catalogue.tasksFor(n.id).flatMap(t => t.other
      ? [t, { ...t.other, section: 'Solved', parent: t.parent }] : [t])
      .map(t => ({ t, f: fold(t.section + ' ' + t.text) })),
    n: n, id: fold(n.id), t: fold(n.t), s: fold(stepOf(n) + ' ' + (n.declaration || '') + ' ' + (n.target || '') + ' ' + KIND[displayKind(n)] + (n.k === 'pr' ? ' checked by machine' : '')),
    x: fold((n.x || n.t).replace(TEX, ' ')), g: fold((n.g || '').replace(TEX, ' ')),
    tex: fold(((n.x + ' ' + (n.g || '')).match(TEX) || []).join(' ') + ' ' + (n.eq || '') + ' ' + (n.math || '')),
    src: (n.src || []).map(sourceOf).filter(r => r.s).map(r => ({
      s: r.s, f: fold(r.s.a + ' ' + r.s.t + ' ' + r.s.y)
    })),
    lean: (n.lean || []).map(ref => {
      const i = ref.indexOf(':'), file = ref.slice(0, i) + '.lean', name = ref.slice(i + 1);
      return { file: file, name: name, f: fold(file + ' ' + name + ' ' + leanName(ref)) };
    })
  }));
  let hits = [], terms = [], searchSet = null, active = -1, blurTimer = 0;
  /* Every word of the query must occur somewhere in a box. A match in the name counts most. */
  function find(q) {
    const code = window.MapIds.resultCode(q.trim());
    const ts = fold(code || q).split(/\s+/).filter(Boolean).slice(0, 8);
    if (!ts.length) return null;
    const out = [];
    index.forEach(e => {
      if (code && e.n.code !== code) return;
      let score = 0, loose = null;
      for (const t of ts) {
        let v, w;
        const i = e.t.indexOf(t);
        if (e.n.code?.toLowerCase() === t || e.id === window.MapIds.searchId(t)) { v = 100; w = 'id'; }
        else if (i >= 0) {
          let j = i;
          while (j > 0 && /[a-z0-9]/.test(e.t[j - 1])) j = e.t.indexOf(t, j + 1);
          v = j === 0 ? 70 : j > 0 ? 60 : 40; w = 't';
        }
        else if (e.s.includes(t)) { v = 22; w = 's'; }
        else if (e.x.includes(t)) { v = 16; w = 'x'; }
        else if (e.lean.some(l => l.f.includes(t))) { v = 14; w = 'lean'; }
        else if (e.g.includes(t)) { v = 12; w = 'g'; }
        else if (e.src.some(r => r.f.includes(t))) { v = 10; w = 'src'; }
        else if (e.tex.includes(t)) { v = 6; w = 'tex'; }
        else if (e.tasks.some(task => task.f.includes(t))) { v = 4; w = 'task'; }
        else return;
        score += v;
        if (!loose && ['x', 'g', 'lean', 'src', 'task'].includes(w)) loose = { w, t };
      }
      out.push({ n: e.n, e: e, score: score, loose: loose });
    });
    out.sort((p, q2) => q2.score - p.score || byPlace(p.n, q2.n));
    return { terms: ts, hits: out };
  }
  function markUp(text, ts) {
    const f = fold(text), spans = [];
    ts.forEach(t => { for (let i = f.indexOf(t); i >= 0; i = f.indexOf(t, i + t.length)) spans.push([i, i + t.length]); });
    if (!spans.length) return esc(text);
    spans.sort((p, q2) => p[0] - q2[0]);
    let out = '', at = 0;
    spans.forEach(sp => {
      if (sp[1] <= at) return;
      const a = Math.max(sp[0], at);
      out += esc(text.slice(at, a)) + '<mark>' + esc(text.slice(a, sp[1])) + '</mark>'; at = sp[1];
    });
    return out + esc(text.slice(at));
  }
  /* a few words around the first match. A formula is kept whole or left out. */
  function excerpt(text, ts) {
    const parts = text.split(/(\\\(.+?\\\)|\s+)/).filter(Boolean);
    const isTex = p => p.startsWith('\\('), isGap = p => /^\s+$/.test(p);
    const at = parts.findIndex(p => !isTex(p) && !isGap(p) && ts.some(t => fold(p).includes(t)));
    if (at < 0) return '';
    const size = p => isTex(p) ? Math.min(p.length - 4, 9) : isGap(p) ? 1 : p.length;
    let a = at, b = at, room = 96 - size(parts[at]), lead = 34;
    while (a > 0 && lead > 0 && room > 0) { a--; lead -= size(parts[a]); room -= size(parts[a]); }
    while (b < parts.length - 1 && room > 0) { b++; room -= size(parts[b]); }
    while (a > 0 && room > 0) { a--; room -= size(parts[a]); }
    while (a < at && isGap(parts[a])) a++;
    while (b > at && isGap(parts[b])) b--;
    const body = parts.slice(a, b + 1).map(p => isTex(p) ? esc(p) : isGap(p) ? ' ' : markUp(p, ts)).join('');
    return (a > 0 ? '… ' : '') + body + (b < parts.length - 1 ? ' …' : '');
  }
  function why(h) {
    if (!h.loose) return '';
    if (h.loose.w === 'task') {
      const { t } = h.e.tasks.find(task => task.f.includes(h.loose.t));
      return `<span class="hit-x">${esc(t.section)} · ${excerpt(t.text, terms) || esc(t.parent)}</span>`;
    }
    if (h.loose.w === 'lean') {
      const l = h.e.lean.find(l2 => l2.f.includes(h.loose.t));
      return l ? `<span class="hit-x mono">${markUp(l.file, terms)} ${markUp(l.name, terms)}</span>` : '';
    }
    if (h.loose.w === 'src') {
      const r = h.e.src.find(r2 => r2.f.includes(h.loose.t));
      return r ? `<span class="hit-x">${markUp(r.s.a + ', ' + r.s.t + ' (' + r.s.y + ')', terms)}</span>` : '';
    }
    const s = excerpt(h.loose.w === 'x' ? h.n.x : h.n.g, terms);
    return s ? `<span class="hit-x">${h.loose.w === 'g' ? 'Taken as given: ' : ''}${s}</span>` : '';
  }
  function row(h, i) {
    const n = h.n, step = stepOf(n);
    return `<li class="hit" role="option" id="hit-${i}" data-hit="${i}" aria-selected="false"><span class="dot ${n.status}"></span><span class="hit-t">${markUp(n.t, terms)}</span>` +
      `<span class="hit-k">${esc(KIND[displayKind(n)])}${step ? ' · ' + esc(step) : ''}</span>${why(h)}</li>`;
  }
  const tally = () => (hits.length ? many(hits.length, 'box matches', 'boxes match') : 'No box matches') + ' “' + qIn.value.trim() + '”.';
  function results() {
    panel.innerHTML = `<h2 tabindex="-1">Search</h2><p>${esc(tally())}${hits.length ? (hits.length === 1 ? ' It is' : ' They are') + ' lit on the map.' : ''}</p>` +
      (hits.length ? `<div class="chips">${hits.map(h => link(h.n)).join('')}</div><p class="note">Pick a box to read it. Clear the search to see the whole map again.</p>`
        : '<p class="note">Try a shorter word, a name such as Maxwell, or the name of a Lean theorem.</p>');
    scroller.scrollTop = 0; shownId = null;
  }
  function closeHits() {
    hitsEl.hidden = true; hitsEl.innerHTML = ''; active = -1;
    qIn.setAttribute('aria-expanded', 'false'); qIn.removeAttribute('aria-activedescendant');
  }
  function drawHits() {
    if (document.activeElement !== qIn || !searchSet || !list.hidden) { closeHits(); return; }
    const top = hits.slice(0, MAXHITS);
    hitsEl.innerHTML = top.length
      ? top.map(row).join('') + (hits.length > top.length ? `<li class="hits-more" role="presentation">Showing ${top.length} of ${hits.length}. All ${hits.length} are lit on the map.</li>` : '')
      : '<li class="hits-more" role="presentation">No box matches. Try the Theorems or Research tab.</li>';
    hitsEl.hidden = false; hitsEl.scrollTop = 0; active = -1;
    qIn.setAttribute('aria-expanded', 'true'); qIn.removeAttribute('aria-activedescendant');
    math(hitsEl);
  }
  function setActive(i, byKey) {
    const rows = hitsEl.querySelectorAll('.hit');
    if (!rows.length) return;
    active = i < 0 ? -1 : (i % rows.length);
    rows.forEach((r, j) => r.setAttribute('aria-selected', String(j === active)));
    if (active < 0) { qIn.removeAttribute('aria-activedescendant'); hover(null); return; }
    qIn.setAttribute('aria-activedescendant', 'hit-' + active);
    const id = hits[active].n.id;
    if (byKey) rows[active].scrollIntoView({ block: 'nearest' });
    hover(id);
    if (byKey && !seen(id)) center(id, true);
  }
  function pick(i) {
    const h = hits[i]; if (!h) return;
    if (compact.matches) { closeHeader(); dropSearch(); }
    closeHits(); pin(h.n.id, { center: true, push: true });
    if (coarse.matches) { qIn.blur(); focusHead(); }
  }
  function runSearch() {
    const res = find(qIn.value);
    hits = res ? res.hits : []; terms = res ? res.terms : [];
    searchSet = res ? new Set(hits.map(h => h.n.id)) : null;
    searchBox.classList.toggle('has', !!qIn.value); qClear.hidden = !qIn.value;
    if (res) { pinned = null; kindFilter = null; keys(); setHash(null); }
    hovered = null;
    paint(); show(); drawHits(); filterList();
    qStatus.textContent = res ? tally() : '';
    if (res && !list.hidden) list.scrollTop = 0;
  }
  /* forget the query without redrawing: the caller redraws */
  function dropSearch() {
    qIn.value = ''; hits = []; terms = []; searchSet = null;
    searchBox.classList.remove('has'); qClear.hidden = true; qStatus.textContent = '';
    if (document.activeElement !== qIn) bar.classList.remove('searching');
    closeHits(); filterList();
  }
  function openSearch() {
    if (compact.matches && !main.hidden) {
      closeHeader();
      searchBtn.setAttribute('aria-expanded', 'true');
    }
    bar.classList.add('searching'); qIn.focus(); qIn.select();
  }
  qIn.addEventListener('input', runSearch);
  qIn.addEventListener('focus', () => { clearTimeout(blurTimer); bar.classList.add('searching'); drawHits(); });
  qIn.addEventListener('blur', () => {
    blurTimer = setTimeout(() => {
      closeHits(); if (hovered) hover(null);
      if (!qIn.value) { bar.classList.remove('searching'); searchBtn.setAttribute('aria-expanded', 'false'); }
    }, 160);
  });
  qIn.addEventListener('keydown', e => {
    const k = e.key, can = !!searchSet && hits.length > 0 && list.hidden;
    if (k === 'ArrowDown' || k === 'ArrowUp') {
      if (!can) return;
      e.preventDefault();
      if (hitsEl.hidden) drawHits();
      const n = hitsEl.querySelectorAll('.hit').length;
      setActive(k === 'ArrowDown' ? active + 1 : (active <= 0 ? n - 1 : active - 1), true);
    } else if (k === 'Enter') {
      if (can) { e.preventDefault(); pick(active < 0 ? 0 : active); }
    } else if (k === 'Escape') {
      if (qIn.value) { e.preventDefault(); qIn.value = ''; runSearch(); } else qIn.blur();
    }
  });
  hitsEl.addEventListener('mousedown', e => e.preventDefault());
  hitsEl.addEventListener('click', e => { const r = e.target.closest('.hit'); if (r) pick(+r.dataset.hit); });
  hitsEl.addEventListener('pointermove', e => {
    if (e.pointerType !== 'mouse') return;
    const r = e.target.closest('.hit');
    if (r && +r.dataset.hit !== active) setActive(+r.dataset.hit, false);
  });
  hitsEl.addEventListener('pointerleave', e => { if (e.pointerType === 'mouse' && active >= 0) setActive(-1, false); });
  qClear.addEventListener('mousedown', e => e.preventDefault());
  qClear.addEventListener('click', () => { qIn.value = ''; runSearch(); qIn.focus(); });
  $('find').addEventListener('click', openSearch);
  document.addEventListener('keydown', e => {
    if (e.key !== '/' || e.ctrlKey || e.metaKey || e.altKey) return;
    const t = e.target;
    if (t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.isContentEditable)) return;
    e.preventDefault();
    if (!directory.hidden) { directory.querySelector('input')?.focus(); return; }
    if (!atlas.hidden) { setView('map'); setHash('map', true); }
    openSearch();
  });

  /* ---------- color modes ---------- */
  /* Status is the default look. Another mode fills each box from the blue ramp in map.css
     (--ramp-0 is near zero, --ramp-n steps) inside a mat of the surface color, and keeps the status
     outlines, so the status still reads. A box with no value keeps the plain surface. The mode is kept
     in the URL as ?color=. */
  const DEBT_SAY = { as: ['assumed', 'assumed'], ci: ['cited', 'cited'], op: ['open', 'open'],
    arrow: ['arrow without a Lean proof', 'arrows without a Lean proof'] };
  const dayOf = (v, time) => new Date(v).toLocaleString('en-US', time
    ? { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' } : { month: 'short', day: 'numeric', year: 'numeric' });
  const COLOR = {
    tasks: { label: 'Tasks', none: 'no tasks',
      note: 'Select a blue number to read the proof tasks attached to that box. A task can extend an existing result. The outline still shows its proof status.',
      value: (i, n) => catalogue.proofCount(n.id) || null, end: String,
      say: (i, v) => v ? many(v, 'proof task', 'proof tasks') : 'no proof tasks' },
    unproved: { label: 'Gaps above', none: '', value: i => i.debts.length, end: String,
      note: 'A gap is an assumed, cited or open box, or an arrow without a Lean proof, on every route above a box. Status shows the assumptions listed in TODO. The +N tags, which count boxes only, are hidden in this mode.',
      say: (i, v) => {
        const c = {}; i.debts.forEach(d => { c[d.type] = (c[d.type] || 0) + 1; });
        const some = i.someRoutes.length ? ', and ' + i.someRoutes.length + ' more on some routes only' : '';
        if (!v) return some ? 'none on every route' + some : 'none';
        return v + ' (' + Object.keys(DEBT_SAY).filter(t => c[t]).map(t => c[t] + ' ' + DEBT_SAY[t][c[t] === 1 ? 0 : 1]).join(', ') + ')' + some;
      } },
    published: { label: 'First published', none: 'no cited work', note: 'The year of the earliest work a box cites.',
      value: i => { const y = parseInt(i.year, 10); return isFinite(y) ? y : null; }, end: String,
      say: (i, v) => v == null ? 'no cited work' : v + ', ' + i.works[0].a },
    checked: { label: 'First checked', none: 'not checked', note: 'When the result first appeared as checked on the map.',
      value: i => { const t = i.firstChecked ? Date.parse(i.firstChecked) : NaN; return isFinite(t) ? t : null; },
      end: (v, fine) => dayOf(v, fine).replace(/, \d{4}$/, ''), say: (i, v) => v == null ? 'not checked by machine' : dayOf(v) },
    lean: { label: 'Lean size', none: 'no Lean name', note: 'How many Lean names a box lists.', value: i => i.theorems || null, end: String,
      say: (i, v) => v == null ? 'no Lean name' : many(v, 'Lean name', 'Lean names') }
  };
  let colorMode = 'status', colorSteps = [];
  const colorBin = {}, colorBox = $('color'), colorSel = $('color-mode'), colorKey = $('color-key');
  [...colorSel.options].forEach(o => { if (COLOR[o.value]) o.textContent = COLOR[o.value].label; });
  const stepText = s => s.lo === s.hi ? s.say(s.lo) : s.say(s.lo) + ' to ' + s.say(s.hi);
  function colorLine(n) {
    const m = COLOR[colorMode];
    if (!m || !MODEL) return '';
    const i = MODEL.info[n.id], v = m.value(i, n), s = colorSteps[colorBin[n.id]];
    const sw = s ? `<i style="background:var(--ramp-${s.q})"></i>` : '<i class="none"></i>';
    const where = s ? ` <span class="step">Step ${colorBin[n.id] + 1} of ${colorSteps.length}: ${esc(stepText(s))}.</span>` : '';
    return `<p class="cval">${sw}<span><b>${esc(m.label)}:</b> ${esc(m.say(i, v))}.${where}</span></p>`;
  }
  /* the key of a color mode, at the top of the panel's guide */
  function colorGuide() {
    const m = COLOR[colorMode];
    if (!m || !MODEL) return '';
    const none = NODES.filter(n => colorBin[n.id] == null).length;
    return `<h3>Color: ${esc(m.label)}</h3><ul class="keylist">` + colorSteps.map(s =>
      `<li><span class="sw" style="background:var(--ramp-${s.q});border-color:var(--ramp-${s.q})"></span><span>${esc(stepText(s))} <span class="step">(${many(s.count, 'box', 'boxes')})</span></span></li>`).join('') +
      (none && m.none ? `<li><span class="sw"></span><span>Plain: ${esc(m.none)} <span class="step">(${many(none, 'box', 'boxes')})</span></span></li>` : '') +
      `</ul><p class="note">${esc(m.note)} Steps split the boxes into groups of about equal size where ties allow, so the steps are not equal ranges.</p>`;
  }
  const rampN = () => clamp(parseInt(getComputedStyle(document.documentElement).getPropertyValue('--ramp-n'), 10) || 5, 2, 9);
  function paintColor() {
    const m = MODEL && COLOR[colorMode];
    Object.keys(colorBin).forEach(id => { delete colorBin[id]; });
    colorSteps = [];
    NODES.forEach(n => {
      const g = nodeEl[n.id];
      g.classList.remove('val', 'empty'); g.style.removeProperty('--cfill'); g.style.removeProperty('--cink');
    });
    if (!m) { world.removeAttribute('data-color'); colorKey.hidden = true; colorKey.innerHTML = ''; return; }
    world.setAttribute('data-color', colorMode);
    const steps = rampN(), vals = NODES.map(n => m.value(MODEL.info[n.id], n));
    const have = vals.filter(v => v != null).sort((a, b) => a - b);
    const lo = have[0], hi = have[have.length - 1], fine = hi - lo < 3 * 864e5;
    /* Equal-count steps: a value's step is the share of boxes below it, so equal values share a step.
       No more steps than distinct values, and a step no box falls in is dropped. The steps left keep
       the two ends of the ramp and spread evenly between them. */
    const bins = Math.min(steps, new Set(have).size);
    const binOf = v => { let below = 0; while (below < have.length && have[below] < v) below++; return Math.min(bins - 1, Math.floor(below / have.length * bins)); };
    const byBin = {};
    vals.forEach(v => {
      if (v == null) return;
      const s = byBin[binOf(v)] || (byBin[binOf(v)] = { lo: v, hi: v, count: 0 });
      s.lo = Math.min(s.lo, v); s.hi = Math.max(s.hi, v); s.count++;
    });
    const usedBins = Object.keys(byBin).map(Number).sort((a, b) => a - b), u = usedBins.length;
    colorSteps = usedBins.map((b, i) => Object.assign(byBin[b], { q: u === 1 ? steps - 1 : Math.round(i * (steps - 1) / (u - 1)), say: v => m.end(v, fine) }));
    NODES.forEach((n, j) => {
      const v = vals[j], g = nodeEl[n.id];
      if (v == null) { g.classList.add('empty'); return; }
      const i = usedBins.indexOf(binOf(v)), q = colorSteps[i].q;
      colorBin[n.id] = i; g.classList.add('val');
      g.style.setProperty('--cfill', `var(--ramp-${q})`); g.style.setProperty('--cink', `var(--ramp-ink-${q})`);
    });
    const end = v => m.end(v, false);   /* the bar has room for the short form; the guide gives times */
    let k = '';
    if (have.length) {
      k += `<span class="end">${esc(end(lo))}</span><span class="ramp">`;
      colorSteps.forEach(s => { k += `<i style="background:var(--ramp-${s.q})" title="${esc(stepText(s) + ': ' + many(s.count, 'box', 'boxes'))}"></i>`; });
      k += `</span><span class="end">${esc(end(hi))}</span>`;
    }
    if (have.length < NODES.length) k += `<span class="none" title="${esc('A plain box: ' + m.none)}"><i></i><span class="w">${esc(m.none)}</span></span>`;
    colorKey.innerHTML = k; colorKey.hidden = false;
    colorKey.setAttribute('aria-label', m.label + (u ? ', in ' + many(u, 'step', 'steps') + ', from the first to the last: ' + colorSteps.map(stepText).join('; ') : '') +
      (have.length < NODES.length ? '. A plain box: ' + m.none + '.' : '.'));
  }
  function setColor(mode, write) {
    colorMode = MODEL && COLOR[mode] ? mode : 'status';
    colorSel.value = colorMode;
    paintColor();
    kept = null;
    if (hovered || pinned) info(hovered || pinned);
    else if (!searchSet && write) intro();
    if (!write) return;
    try {
      const u = new URL(location.href);
      if (colorMode === 'status') u.searchParams.delete('color'); else u.searchParams.set('color', colorMode);
      history.replaceState(null, '', u.href);
    } catch (err) { /* the mode in the URL is optional */ }
  }
  colorKey.setAttribute('role', 'img');
  if (!MODEL) colorBox.hidden = true;
  colorSel.addEventListener('change', () => setColor(colorSel.value, true));
  /* the ramp has its own steps per theme */
  const darkQuery = window.matchMedia ? window.matchMedia('(prefers-color-scheme: dark)') : null;
  const repaint = () => { paintColor(); if (!hovered && !pinned && !searchSet) intro(); };
  if (darkQuery && darkQuery.addEventListener) darkQuery.addEventListener('change', repaint);
  if (window.MutationObserver) new MutationObserver(repaint).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  setColor(new URLSearchParams(location.search).get('color'), false);

  /* ---------- start ---------- */
  function fromHash(animate) {
    const hash = location.hash.slice(1);
    const registered = NODES.find(n => n.code && n.code === hash.toUpperCase());
    let route = registered?.id || window.MapIds.resolve(hash, byId, window.MAP_TOPICS);
    // A completed task may still have a bookmarked filter with no rows.
    const [view, result] = route.split('/');
    if (view === 'proofs' && byId[result]?.k === 'pr' && !catalogue.proofCount(result)) route = result;
    if (route !== hash) history.replaceState(history.state, '', '#' + route);
    const [id, target] = route.split('/');
    const boxId = Object.hasOwn(byId, id);
    const viewName = ['overview', 'list', 'research', 'proofs', 'theorems'].includes(id) ? id : 'map';
    const wasHidden = main.hidden;
    setView(viewName, target, true);
    if (viewName !== 'map') return;
    setInfo(boxId);
    kindFilter = null;
    if (id === 'lean-axioms') {
      dropSearch(); used();
      pinned = null; hovered = null; kept = null;
      keys(); paint(); show(); frameBoxes(sources[0].boxes, animate && !wasHidden);
      return;
    }
    if (id === 'unsolved') {
      dropSearch(); used();
      pinned = null; hovered = null; kept = null; kindFilter = 'op';
      keys(); paint(); show();
      frameBoxes(regions.filter(r => r.openKind)
        .flatMap(r => r.boxes), animate && !wasHidden);
      return;
    }
    keys();
    if (boxId) {
      dropSearch();
      pinned = id; hovered = null; kept = null; kindFilter = null; keys();
      hideHint(); paint(); show(); center(id, animate && !wasHidden);
      if (animate) panelStatus.textContent = byId[id].t + '. ' + KIND[displayKind(byId[id])] + '. Its details are in the panel.';
    } else {
      pinned = null; hovered = null; kept = null; paint(); show();
      fit(false);
    }
  }
  if (window.ResizeObserver) new ResizeObserver(() => {
    if (main.hidden) return;
    if (!touched) { fit(false); return; }
    const r = box();
    // When the inspector shrinks the stage, keep a selected node above
    // the zoom controls without changing the user's zoom.
    if (compact.matches && pinned && main.classList.contains('info-open') && !frame) {
      const b = L.byId[pinned], w = r.width, h = Math.max(0, r.height - reserve().foot);
      const x = b.cx * view.k + view.x, y = b.cy * view.k + view.y;
      const dx = Math.min(w / 2, b.w * view.k / 2 + 8), dy = Math.min(h / 2, b.h * view.k / 2 + 8);
      view.x += clamp(x, dx, w - dx) - x;
      view.y += clamp(y, dy, h - dy) - y;
    }
    hold(r); apply(r);
  }).observe(svg);
  if (window.ResizeObserver) new ResizeObserver(markWide).observe(scroller);
  window.addEventListener('hashchange', () => fromHash(true));
  fromHash(false);
  if (document.fonts) document.fonts.ready.then(() => {
    widths.clear(); sharedName = 0; drawnScale = undefined;
    NODES.forEach(n => { n._name = null; n._detailKey = null; });
    if (!main.hidden) apply();
  });
})();
