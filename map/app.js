/* Proof map: draws the boxes and arrows, zoom and pan, the inspector, and the list view. */
(function () {
  'use strict';
  const NODES = window.MAP_NODES || [], LINKS = window.MAP_LINKS || {};
  const RECENT = window.MAP_RECENT || [];
  const SOURCES = window.MAP_SOURCES || {};
  if (!NODES.length || !window.MapLayout) return;
  const stats = window.MAP_LEAN;
  const LEAN_NOTE = (stats ? `The Lean project has ${stats.files} proof files and ${stats.theorems.toLocaleString('en-US')} theorems and lemmas. ` : '') +
    'A checked box means Lean accepted a statement from the hypotheses in its proof. The audit checks for skipped proofs and new axioms. Deciding whether those hypotheses describe nature takes physical evidence.';
  const L = window.MapLayout.compute(NODES), G = L.G, NS = 'http://www.w3.org/2000/svg';
  const KIND = { setting: 'Setting', ax: 'Axiom', pr: 'Checked by machine', as: 'Assumed', ci: 'Cited', op: 'Open' };
  const startingPoint = n => n.k === 'ax' || n.k === 'setting';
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
  L.edges.forEach(e => {
    e.evidence = LINKS[e.from + '>' + e.to] || {kind: 'unknown'};
    e.style = e.evidence.kind === 'proof' ? 'proof' : e.evidence.kind === 'premise' ? 'premise' : 'words';
    (up[e.to] = up[e.to] || []).push(e);
    (down[e.from] = down[e.from] || []).push(e);
  });
  function reach(id, map, key) {
    const seen = new Set(), stack = [id];
    while (stack.length) (map[stack.pop()] || []).forEach(e => { if (!seen.has(e[key])) { seen.add(e[key]); stack.push(e[key]); } });
    return seen;
  }
  const byPlace = (p, q) => p.r - q.r || p.c - q.c;
  NODES.forEach(n => {
    n.anc = reach(n.id, up, 'from'); n.desc = reach(n.id, down, 'to');
    n.unproved = [...n.anc].map(i => byId[i]).filter(m => !startingPoint(m) && m.k !== 'pr').sort(byPlace);
    n.whole = n.k === 'pr' && !n.unproved.length;
  });

  /* ---------- drawing ---------- */
  const svg = $('map'), world = el('g', { id: 'world' });
  const gReg = el('g', { 'aria-hidden': 'true' }), gGrp = el('g', { class: 'group', 'aria-hidden': 'true' });
  const gEdge = el('g', { 'aria-hidden': 'true' }), gNode = el('g');
  [gReg, gGrp, gEdge, gNode].forEach(g => world.appendChild(g));
  svg.appendChild(world);

  const at = (c, r) => [G.MX + c * G.COLW + G.NODEW / 2, L.rowTop(r) + G.NODEH / 2];
  [['Quantum theory', 1.7, 5.45], ['Space and time', 11.7, 7.2], ['Particles and forces', 2.05, 11.5],
    ['Gravity', 11.25, 13.45], ['Anti-de Sitter space', 17.0, 14.9], ['Open problems', 8.2, 21.0]].forEach(t => {
    const p = at(t[1], t[2]);
    gReg.appendChild(el('text', { class: 'region', x: p[0], y: p[1] + 26 }, t[0]));
  });
  [['Part one. Five axioms about information', 'A1', 'A5'],
    ['Part two. Four axioms about space and time', 'S1', 'S4']].forEach(t => {
    const a = L.byId[t[1]], b = L.byId[t[2]], y = G.ROW1_Y - 9;
    gGrp.appendChild(el('text', { x: a.x, y: y - 8 }, t[0]));
    gGrp.appendChild(el('line', { x1: a.x, y1: y, x2: b.x + b.w, y2: y }));
  });

  L.edges.forEach(e => {
    e.path = el('path', { class: 'edge ' + e.style, d: e.d,
      'data-from': e.from, 'data-to': e.to, 'data-kind': e.evidence.kind });
    e.tip = el('polygon', { class: 'head', points: e.head });
    gEdge.appendChild(e.path); gEdge.appendChild(e.tip);
  });

  function shape(n, b) {
    if (n.k === 'as') {
      const c = 11, x = b.x, y = b.y, w = b.w, h = b.h;
      return el('path', { class: 'shape', d: `M${x + c} ${y}H${x + w - c}L${x + w} ${y + c}V${y + h - c}L${x + w - c} ${y + h}H${x + c}L${x} ${y + h - c}V${y + c}Z` });
    }
    const rx = startingPoint(n) ? (n.span ? 11 : b.h / 2) : n.k === 'op' ? 24 : n.k === 'ci' ? 1.5 : 9;
    return el('rect', { class: 'shape', x: b.x, y: b.y, width: b.w, height: b.h, rx: rx });
  }
  const GLYPH = { pr: 'M-4 .5l2.7 2.8 5.3-6.2', as: 'M-4.2 0H4.2M0-4.2V4.2', ci: 'M-2.3-3.6v3.3M2.3-3.6v3.3' };
  const defs = el('defs');
  svg.appendChild(defs);
  const nodeEl = {}, order = NODES.slice().sort(byPlace);
  order.forEach((n, i) => {
    const b = L.byId[n.id];
    const g = el('g', {
      class: 'node ' + n.k + (n.whole ? ' whole' : '') + (n.span ? ' wide' : '') + (RECENT.some(r => r.id === n.id) ? ' fresh' : ''),
      'data-id': n.id, role: 'button', tabindex: i === 0 ? 0 : -1,
      'aria-label': n.t + '. ' + KIND[n.k] + (RECENT.some(r => r.id === n.id) ? '. Recently proved' : '') + '.'
    });
    g.appendChild(el('rect', { class: 'ring', x: b.x - 5, y: b.y - 5, width: b.w + 10, height: b.h + 10, rx: 13 }));
    g.appendChild(shape(n, b));
    const clip = el('clipPath', { id: 'nclip-' + n.id, clipPathUnits: 'userSpaceOnUse' });
    clip.appendChild(el('rect', { x: b.x + 1, y: b.y + 1, width: b.w - 2, height: b.h - 2 }));
    defs.appendChild(clip);
    const copy = el('g', { class: 'copy', 'clip-path': 'url(#nclip-' + n.id + ')' });
    g.appendChild(copy);
    n._copy = copy; n._box = b;
    if (!startingPoint(n)) {
      const badge = el('g', { class: 'badge', transform: `translate(${b.x + 13} ${b.y + 1})` });
      badge.appendChild(el('circle', { r: 8.6 }));
      badge.appendChild(n.k === 'op' ? el('text', { y: 4, 'text-anchor': 'middle' }, '?') : el('path', { d: GLYPH[n.k] }));
      g.appendChild(badge);
    }
    const extra = n.unproved.length;
    if (n.k === 'pr' && extra) {
      const m = el('g', { class: 'more' });
      m.appendChild(el('rect', { x: b.x + b.w - 37, y: b.y - 8, width: 30, height: 16, rx: 8 }));
      m.appendChild(el('text', { x: b.x + b.w - 22, y: b.y + 3.6 }, '+' + extra));
      g.appendChild(m);
    }
    gNode.appendChild(g); nodeEl[n.id] = g;
  });

  /* ---------- highlight ---------- */
  let pinned = null, hovered = null, kindFilter = null;
  function paint() {
    const id = hovered || pinned, on = new Set();
    let upSet = null, downSet = null;
    if (id) {
      upSet = new Set(byId[id].anc); upSet.add(id);
      downSet = new Set(byId[id].desc); downSet.add(id);
      upSet.forEach(v => on.add(v)); downSet.forEach(v => on.add(v));
    } else if (kindFilter) NODES.forEach(n => { if (n.k === kindFilter) on.add(n.id); });
    else if (searchSet) searchSet.forEach(v => on.add(v));
    world.classList.toggle('dim', !!(id || kindFilter || searchSet));
    placeTip();
    NODES.forEach(n => { nodeEl[n.id].classList.toggle('on', on.has(n.id)); nodeEl[n.id].classList.toggle('sel', n.id === pinned); });
    L.edges.forEach(e => {
      const isUp = !!upSet && upSet.has(e.from) && upSet.has(e.to);
      const isDown = !!downSet && downSet.has(e.from) && downSet.has(e.to);
      [e.path, e.tip].forEach(x => { x.classList.toggle('on', isUp || isDown); x.classList.toggle('down', isDown && !isUp); });
    });
  }

  /* ---------- inspector ---------- */
  const panel = $('panel');
  function math(elm) {
    if (!window.renderMathInElement) return;
    try {
      window.renderMathInElement(elm, { delimiters: [{ left: '\\[', right: '\\]', display: true }, { left: '\\(', right: '\\)', display: false }], throwOnError: false });
    } catch (err) { /* the raw formula stays readable */ }
  }
  const link = (n, cls) => `<button type="button" class="link ${cls || ''}" data-go="${n.id}"><span class="dot ${n.k}"></span>${esc(n.t)}</button>`;
  const stepOf = n => (n.s && n.s.toLowerCase() !== KIND[n.k].toLowerCase()) ? n.s : n.k === 'ax' ? (/^A\d/.test(n.id) ? 'Part one' : 'Part two') : '';
  const pill = n => `<span class="pill ${n.k}">${KIND[n.k]}</span>`;
  function chain(n) {
    const rest = many(n.desc.size, 'box rests', 'boxes rest') + ' on it.';
    if (n.id === 'setting') return 'The frame in which the axioms are stated. ' + rest;
    if (n.k === 'ax') return 'An axiom. ' + rest;
    if (n.k === 'as') return 'An extra hypothesis used by the proofs below. ' + rest;
    if (n.k === 'ci') return 'Cited. An established result taken from the literature. The machine has not checked it here.';
    if (n.k === 'op') return 'Open. Not proved in the literature.';
    const S = new Set(n.anc); S.add(n.id);
    const edges = L.edges.filter(e => S.has(e.from) && S.has(e.to));
    const proofs = edges.filter(e => e.style === 'proof').length;
    const premises = edges.filter(e => e.style === 'premise').length;
    let s = 'Lean checked the stated result under its hypotheses. ';
    if (n.unproved.length) s += 'Its proof paths include ' + many(n.unproved.length, 'assumed or cited result', 'assumed or cited results') + '. ';
    if (edges.length) s += 'The paths above contain ' + many(proofs, 'Lean proof link', 'Lean proof links') + ', ' +
      many(premises, 'stated premise', 'stated premises') + ' and ' + many(edges.length - proofs - premises, 'other link', 'other links') + '.';
    return s;
  }
  const GITHUB = 'https://github.com/kuprel/physics-lean/blob/main/lean/';
  function leanList(n) {
    if (!(n.lean && n.lean.length))
      return '<p class="note">This claim is not written in Lean.</p>';
    const decls = window.MAP_DECLS || {};
    const files = {};
    const fresh = new Set(RECENT.filter(r => r.id === n.id).map(r => r.name));
    (n.lean || []).forEach(ref => {
      const i = ref.indexOf(':');
      (files[ref.slice(0, i)] = files[ref.slice(0, i)] || []).push({ name: ref.slice(i + 1), ref: ref });
    });
    return Object.keys(files).map(f => `<span class="file"><b>${esc(f)}.lean</b></span>` +
      files[f].map(item => {
        const d = decls[item.ref];
        const mark = fresh.has(item.name) ? ' new' : '';
        const badge = fresh.has(item.name) ? '<b class="fresh">new</b>' : '';
        const name = esc(item.name) + badge;
        const head = d
          ? `<a class="thm${mark}" href="${GITHUB}${d.file}#L${d.line}" target="_blank" rel="noopener noreferrer">${name}</a>`
          : `<span class="thm${mark}">${name}</span>`;
        const body = d && d.text ? `<pre class="sig">${esc(d.text)}</pre>` : '';
        return head + body;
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
    return RECENT.map(r => `<li><button type="button" class="link fresh" data-go="${esc(r.id)}"><span class="dot pr"></span><span><b>${esc(r.name)}</b> ${esc(r.say)}</span></button></li>`).join('');
  }
  const linkNotes = {
    premise: 'Stated premise. The argument uses this input as a hypothesis.',
    missing: 'Separate proofs. No dependency between the listed Lean theorems was found.',
    context: 'The physical interpretation is explained in words.',
    open: 'This arrow concerns an open question.',
    cited: 'This arrow uses a result cited from the literature.',
    unknown: 'This arrow has no current proof index entry.'
  };
  function evidence(e) {
    const {kind, path} = e.evidence;
    const label = '<b>' + esc(byId[e.from].t) + '</b> ';
    const explanation = kind === 'proof' ? 'A checked proof uses the following chain, starting with the caller.' +
      '<code>' + path.map(esc).join(' → ') + '</code>' : linkNotes[kind];
    return '<li>' + label + explanation + '</li>';
  }
  function info(id) {
    const n = byId[id];
    const ups = (up[id] || []).slice().sort((p, q) => byPlace(byId[p.from], byId[q.from]));
    const downs = (down[id] || []).slice().sort((p, q) => byPlace(byId[p.to], byId[q.to]));
    let h = `<div class="meta">${pill(n)}<span class="step">${esc(stepOf(n))}</span></div><h2>${esc(n.t)}</h2><p>${esc(n.x)}</p>`;
    h += colorLine(n);
    const formula = n.math || n.eq || '';
    h += formula
      ? `<h3>In mathematics</h3><div class="eq">\\[${esc(formula)}\\]</div>`
      : `<h3>In mathematics</h3><p class="note">This claim has no mathematical statement.</p>`;
    h += `<h3>In Lean</h3><div class="lean">${leanList(n)}</div>`;
    h += `<h3>In the literature</h3>${sourceList(n)}`;
    if (n.g) h += `<h3>Taken as given</h3><p class="given">${esc(n.g)}</p>`;
    h += `<h3>Where it stands</h3><p>${esc(chain(n))}</p>`;
    if (n.k === 'pr' && n.unproved.length) h += `<div class="chips">${n.unproved.map(m => link(m)).join('')}</div>`;
    if (ups.length) h += `<h3>${n.alternatives ? 'Either proof suffices' : 'Rests on'}</h3><div class="chips">${ups.map(e => link(byId[e.from], e.style)).join('')}</div>`;
    if (downs.length) h += `<h3>Leads to</h3><div class="chips">${downs.map(e => link(byId[e.to], e.style)).join('')}</div>`;
    if (ups.length) h += '<details class="evidence"><summary>Check the incoming arrows</summary><ul>' + ups.map(evidence).join('') + '</ul></details>';
    panel.innerHTML = h; panel.scrollTop = 0; math(panel);
  }
  const count = {}; NODES.forEach(n => { count[n.k] = (count[n.k] || 0) + 1; });
  const wholeCount = NODES.filter(n => n.whole).length, proofCount = L.edges.filter(e => e.style === 'proof').length;
  const line = dash => `<svg viewBox="0 0 26 10" aria-hidden="true"><path d="M1 5H19" fill="none" stroke="currentColor" stroke-width="1.6"${dash ? ' stroke-dasharray="' + dash + '"' : ''}/><path d="M25 5L18 2V8Z" fill="currentColor"/></svg>`;
  function intro() {
    panel.innerHTML = `<h2>How to read the map</h2>
${RECENT.length ? `<h3>Recently proved</h3><ul class="recent">${recentList()}</ul><p class="note">The latest proofs are green on the map.</p>` : ''}
<p>Each box is one result. An arrow runs from a box to a result that uses it. The axioms are in the top row and the open problems are at the bottom.</p>
<p>Hover over a box to read it here in plain words. Click it to keep it. That also lights up everything it rests on, back to the axioms, and in blue everything that follows from it.</p>
<p>Zoom in and a box opens. Far away it is only a name. Closer, the statement written for the box. Closer still, the formula and the theorems.</p>
<p>To find a box, type in the search field, or press <kbd>/</kbd> first. It looks in the names, in the text and in the names of the Lean theorems. Every box is stated in mathematics and in Lean. A name under In Lean opens that line on GitHub. Under In the literature, a box names the papers and books where its result was first proved or its principle stated. Search finds those authors too.</p>
<h3>The boxes</h3>
<ul class="keylist">
<li><span class="sw ax"></span><span><b>Axiom.</b> Five axioms about information and four about space and time. The banner above them describes the setting.</span></li>
<li><span class="sw pr"></span><span><b>Checked by machine.</b> The statement is proved in Lean from the assumptions written in the theorem. A filled box has nothing unproved above it. A tag such as +3 counts the boxes above it that are assumed, cited or open.</span></li>
<li><span class="sw as"></span><span><b>Assumed.</b> An extra assumption that a proof takes as given, or an input from experiment.</span></li>
<li><span class="sw ci"></span><span><b>Cited.</b> Established physics or mathematics that is not checked here.</span></li>
<li><span class="sw op"></span><span><b>Open.</b> Not proved in the literature.</span></li>
</ul>
<h3>The arrows</h3>
<ul class="keylist">
<li>${line()}<span><b>Proof.</b> A listed theorem uses an earlier theorem, directly or through other declarations. The index reads Lean’s compiled proof terms.</span></li>
<li>${line('1 3')}<span><b>Premise.</b> The map records a starting point or hypothesis. The proof takes it as given.</span></li>
<li>${line('4 3')}<span><b>Other link.</b> A citation, an open question, a physical interpretation, or two checked results without a proof linking them.</span></li>
</ul>
<h3>What remains</h3>
<p>Box colors describe results. Lines describe the connections between them. Select a box and open <b>Check the incoming arrows</b> to see the proof names or the reason for each gap. One verified use links two boxes even when they contain several results.</p>
<h3>The count</h3>
<p class="tally">${NODES.length} boxes: ${count.ax} axioms, one setting, ${count.pr} checked by machine, ${count.as} assumed, ${count.ci} cited, ${count.op} open. ${many(wholeCount, 'checked box has', 'checked boxes have')} nothing unproved above. Of ${L.edges.length} arrows, ${proofCount} link theorems through compiled Lean proofs.</p>
<h3>The machine</h3>
<p class="note">${esc(LEAN_NOTE)}</p>`;
  }
  function show() { const id = hovered || pinned; if (id) info(id); else if (searchSet) results(); else intro(); }

  /* ---------- zoom and pan ---------- */
  const view = { k: 1, x: 0, y: 0 }, zoomLevel = $('zoom-level');
  const reduce = window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)') : { matches: false };
  let touched = false, frame = 0;
  function used() { touched = true; $('stage').classList.add('used'); }
  const box = () => svg.getBoundingClientRect();
  const fitK = () => { const r = box(); return Math.max(0.05, Math.min((r.width - 28) / L.W, (r.height - 28) / L.H)); };
  /* How many readable lines fit in a box of this height at zoom k.
     The type stays about the same size on screen, so a closer box holds more lines. */
  function lineBudget(k, h) {
    const screenH = h * k;
    if (screenH < 22) return { n: 0, fs: 12 / Math.max(k, 0.05), lh: 16 };
    const screenFs = screenH < 34 ? 10.5 : 12.5;
    const fs = screenFs / k, lh = fs * 1.28;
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
  function wrapWords(text, chars) {
    const words = text.split(' ').filter(Boolean), out = [];
    let cur = '';
    words.forEach(w => {
      const next = cur ? cur + ' ' + w : w;
      if (cur && next.length > chars) { out.push(cur); cur = w; }
      else cur = next;
    });
    if (cur) out.push(cur);
    return out;
  }
  function extraLines(n, slots, chars) {
    const out = [], bits = [];
    const fresh = new Set(RECENT.filter(r => r.id === n.id).map(r => r.name));
    const names = (n.lean || []).map(ref => ref.slice(ref.indexOf(':') + 1));
    names.filter(nm => fresh.has(nm)).forEach(nm => bits.push({ t: nm, k: 'code fresh', wrap: false }));
    const sen = firstSentence(n.x);
    if (sen && sen.toLowerCase() !== plainTex(n.t).toLowerCase()) bits.push({ t: sen, k: 'more', wrap: true });
    const eq = n.eq ? plainTex(n.eq) : '';
    if (eq) bits.push({ t: eq, k: 'eq', wrap: true });
    names.filter(nm => !fresh.has(nm)).slice(0, 3).forEach(nm => bits.push({ t: nm, k: 'code', wrap: false }));
    for (let i = 0; i < bits.length && out.length < slots; i++) {
      const lines = bits[i].wrap ? wrapWords(bits[i].t, chars) : [bits[i].t];
      for (let j = 0; j < lines.length && out.length < slots; j++) {
        if (lines[j].length > chars) { if (!bits[i].wrap) break; continue; }
        out.push({ t: lines[j], k: bits[i].k });
      }
    }
    return out;
  }
  function boxWidth(n) { return n._box.w - (n.span ? 36 : 28); }
  function tagOf(n) { return n.k === 'ax' && !n.span ? 'tag' : ''; }
  /* Every designed line, once each one fits. Otherwise only the first line. */
  function rowsFor(n, budget) {
    const claim = n.l.split('|').map(s => s.trim()).filter(Boolean);
    const width = boxWidth(n);
    const chars = Math.max(4, Math.floor(width / (budget.fs * 0.56)));
    const brief = claim[0].replace(/[,:;]$/, '');
    if (budget.n < claim.length) {
      return { rows: [{ t: brief, k: tagOf(n), fs: budget.fs }], claims: 1, width: width };
    }
    const rows = claim.map((t, j) => ({ t: t, k: j === 0 ? tagOf(n) : '', fs: budget.fs }));
    extraLines(n, budget.n - claim.length, chars).forEach(row => { row.fs = budget.fs; rows.push(row); });
    return { rows: rows, claims: claim.length, width: width };
  }
  function textWidth(node) {
    try { return node.getComputedTextLength(); }
    catch (err) { return 0; }
  }
  /* Largest type that stays at least 8px on screen and still fits the box. */
  function shrinkBrief(n, row, width) {
    const b = n._box;
    const minFs = 8 / Math.max(view.k, 0.05);
    if (minFs > row.fs) return null;
    const measure = fs => {
      const probe = el('text', { x: b.cx, y: b.y + b.h / 2, class: 'line' + (row.k ? ' ' + row.k : '') }, row.t);
      probe.style.fontSize = fs.toFixed(2) + 'px';
      n._copy.appendChild(probe);
      const w = textWidth(probe);
      probe.remove();
      return w;
    };
    if (measure(minFs) > width) return null;
    if (measure(row.fs) <= width) return { t: row.t, k: row.k, fs: row.fs };
    let lo = minFs, hi = row.fs, best = minFs;
    for (let i = 0; i < 8; i++) {
      const mid = (lo + hi) / 2;
      if (measure(mid) <= width) { best = mid; lo = mid; }
      else hi = mid;
    }
    return { t: row.t, k: row.k, fs: best };
  }
  let detailKey = '';
  function layoutRows(n, rows) {
    const g = n._copy, b = n._box;
    while (g.firstChild) g.removeChild(g.firstChild);
    if (!rows.length) return;
    const lhOf = row => row.fs * 1.28;
    const block = rows.reduce((sum, row) => sum + lhOf(row), 0);
    const top = rows[0].fs;
    let y = b.y + Math.max(top * 0.92, (b.h - block) / 2 + top * 0.78);
    if (!startingPoint(n) && rows.length > n.l.split('|').length) y = Math.max(y, b.y + 14);
    const maxY = b.y + b.h - 3;
    rows.forEach(row => {
      const lh = lhOf(row);
      if (y > maxY) return;
      const text = el('text', { x: b.cx, y: y.toFixed(2), class: 'line' + (row.k ? ' ' + row.k : '') }, row.t);
      text.style.fontSize = row.fs.toFixed(2) + 'px';
      g.appendChild(text);
      y += lh;
    });
  }
  function paintDetail() {
    const probe = lineBudget(view.k, G.NODEH);
    const wide = lineBudget(view.k, G.BANNER_H);
    const key = probe.n + ':' + wide.n + ':' + Math.round(view.k * 40);
    if (key === detailKey) return;
    detailKey = key;
    world.dataset.lod = String(probe.n);
    NODES.forEach(n => {
      const budget = n.span ? lineBudget(view.k, n._box.h) : probe;
      if (!budget.n) { while (n._copy.firstChild) n._copy.removeChild(n._copy.firstChild); return; }
      const built = rowsFor(n, budget);
      layoutRows(n, built.rows);
      const kids = [...n._copy.children];
      let overflow = false;
      for (let i = 0; i < built.claims && i < kids.length; i++) {
        if (textWidth(kids[i]) > built.width + 0.5) overflow = true;
      }
      if (overflow) {
        const brief = shrinkBrief(n, { t: built.rows[0].t.replace(/[,:;]$/, ''), k: tagOf(n), fs: budget.fs }, built.width);
        layoutRows(n, brief ? [brief] : []);
        return;
      }
      for (let i = kids.length - 1; i >= built.claims; i--) {
        if (textWidth(kids[i]) > built.width + 0.5) kids[i].remove();
      }
    });
  }
  function apply() {
    world.setAttribute('transform', `translate(${view.x.toFixed(2)} ${view.y.toFixed(2)}) scale(${view.k.toFixed(4)})`);
    world.style.setProperty('--k', view.k.toFixed(3));
    const far = clamp((0.62 - view.k) / 0.28, 0, 1);
    gReg.style.opacity = (0.05 + far * 0.32).toFixed(3);
    zoomLevel.textContent = Math.round(view.k * 100) + '%';
    paintDetail();
    placeTip();
  }
  /* a small name tag at the pointer, for when the map is too small to read */
  const tip = $('tip');
  function placeTip() {
    const id = hovered;
    if (!id || G.NODEH * view.k >= 22) { tip.hidden = true; return; }
    const b = L.byId[id], r = box(), above = b.y * view.k + view.y - 8;
    tip.textContent = byId[id].t;
    tip.classList.toggle('below', above < 44);
    tip.style.left = clamp(b.cx * view.k + view.x, 96, Math.max(96, r.width - 96)) + 'px';
    tip.style.top = (above < 44 ? (b.y + b.h) * view.k + view.y + 8 : above) + 'px';
    tip.hidden = false;
  }
  function hold() {
    const r = box(), w = L.W * view.k, h = L.H * view.k, m = 90;
    view.x = clamp(view.x, m - w, r.width - m); view.y = clamp(view.y, m - h, r.height - m);
  }
  function go(t, animate) {
    cancelAnimationFrame(frame);
    if (!animate || reduce.matches) { view.k = t.k; view.x = t.x; view.y = t.y; hold(); apply(); return; }
    const s = { k: view.k, x: view.x, y: view.y }, t0 = performance.now();
    (function step(now) {
      const u = clamp((now - t0) / 300, 0, 1), q = u < 0.5 ? 2 * u * u : 1 - Math.pow(-2 * u + 2, 2) / 2;
      view.k = s.k + (t.k - s.k) * q; view.x = s.x + (t.x - s.x) * q; view.y = s.y + (t.y - s.y) * q;
      apply();
      if (u < 1) frame = requestAnimationFrame(step);
    })(t0);
  }
  function fit(animate) { const r = box(), k = fitK(); go({ k: k, x: (r.width - L.W * k) / 2, y: (r.height - L.H * k) / 2 }, animate); }
  function zoomAt(px, py, f) {
    cancelAnimationFrame(frame);
    const k = clamp(view.k * f, fitK() * 0.7, 3), wx = (px - view.x) / view.k, wy = (py - view.y) / view.k;
    view.k = k; view.x = px - wx * k; view.y = py - wy * k; hold(); apply(); used();
  }
  function zoomBy(f) { const r = box(); zoomAt(r.width / 2, r.height / 2, f); }
  function center(id, animate) {
    const r = box(), b = L.byId[id], k = clamp(Math.max(view.k, 0.95), 0.2, 1.25);
    touched = true;
    go({ k: k, x: r.width / 2 - b.cx * k, y: r.height / 2 - b.cy * k }, animate);
  }
  function seen(id) {
    const r = box(), b = L.byId[id], x = b.cx * view.k + view.x, y = b.cy * view.k + view.y;
    return x > 60 && x < r.width - 60 && y > 40 && y < r.height - 40;
  }

  svg.addEventListener('wheel', e => {
    e.preventDefault();
    const r = box(), f = Math.exp(-e.deltaY * (e.ctrlKey ? 0.012 : e.deltaMode ? 0.05 : 0.0017));
    zoomAt(e.clientX - r.left, e.clientY - r.top, f);
  }, { passive: false });
  svg.addEventListener('dblclick', e => { const r = box(); zoomAt(e.clientX - r.left, e.clientY - r.top, 1.6); });

  const ptrs = new Map();
  let drag = null, moved = false, pinch = null;
  svg.addEventListener('pointerdown', e => {
    ptrs.set(e.pointerId, [e.clientX, e.clientY]);
    cancelAnimationFrame(frame);
    if (ptrs.size === 1) { drag = { px: e.clientX, py: e.clientY, x: view.x, y: view.y }; moved = false; }
    pinch = null;
  });
  svg.addEventListener('pointermove', e => {
    if (!ptrs.has(e.pointerId)) return;
    ptrs.set(e.pointerId, [e.clientX, e.clientY]);
    if (ptrs.size === 2) {
      const pq = [...ptrs.values()], r = box();
      const d = Math.hypot(pq[0][0] - pq[1][0], pq[0][1] - pq[1][1]) || 1;
      const mx = (pq[0][0] + pq[1][0]) / 2 - r.left, my = (pq[0][1] + pq[1][1]) / 2 - r.top;
      if (pinch) { view.x += mx - pinch.mx; view.y += my - pinch.my; zoomAt(mx, my, d / pinch.d); }
      pinch = { d: d, mx: mx, my: my }; moved = true;
    } else if (drag) {
      const dx = e.clientX - drag.px, dy = e.clientY - drag.py;
      if (!moved && Math.hypot(dx, dy) > 4) {
        moved = true; svg.classList.add('grabbing');
        try { svg.setPointerCapture(e.pointerId); } catch (err) { /* not capturable */ }
      }
      if (moved) { view.x = drag.x + dx; view.y = drag.y + dy; hold(); apply(); used(); if (hovered) hover(null); }
    }
  });
  function lift(e) {
    ptrs.delete(e.pointerId); pinch = null;
    if (ptrs.size === 1) { const p = [...ptrs.values()][0]; drag = { px: p[0], py: p[1], x: view.x, y: view.y }; }
    if (!ptrs.size) { drag = null; svg.classList.remove('grabbing'); }
  }
  svg.addEventListener('pointerup', lift);
  svg.addEventListener('pointercancel', lift);
  svg.addEventListener('click', e => {
    if (moved) { moved = false; return; }
    const g = e.target.closest ? e.target.closest('.node') : null;
    pin(g ? (pinned === g.dataset.id ? null : g.dataset.id) : null);
  });

  /* ---------- hover, pin, keyboard ---------- */
  function hover(id) { if (hovered === id) return; hovered = id; paint(); show(); }
  function setHash(id) {
    try { history.replaceState(null, '', id ? '#' + id : location.pathname + location.search); }
    catch (err) { try { location.hash = id || ''; } catch (err2) { /* the hash is optional */ } }
  }
  function pin(id, opts) {
    pinned = id; hovered = null;
    if (id) { kindFilter = null; keys(); }
    paint(); show(); setHash(id);
    if (id && opts && opts.center) center(id, true);
  }
  gNode.addEventListener('pointerover', e => {
    if (e.pointerType !== 'mouse' || (drag && moved)) return;
    const g = e.target.closest('.node'); if (g) hover(g.dataset.id);
  });
  gNode.addEventListener('pointerout', e => {
    if (e.pointerType !== 'mouse') return;
    const g = e.target.closest('.node');
    if (g && !(e.relatedTarget && g.contains(e.relatedTarget))) hover(null);
  });
  gNode.addEventListener('focusin', e => {
    const g = e.target.closest('.node'); if (!g) return;
    order.forEach(n => nodeEl[n.id].setAttribute('tabindex', n.id === g.dataset.id ? 0 : -1));
    let keyboard = false;
    try { keyboard = g.matches(':focus-visible'); } catch (err) { keyboard = true; }
    if (keyboard) { hover(g.dataset.id); if (!seen(g.dataset.id)) center(g.dataset.id, true); }
  });
  gNode.addEventListener('focusout', () => hover(null));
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
    if (k === 'Enter' || k === ' ') { e.preventDefault(); pin(pinned === id ? null : id); hover(id); }
    else if (k === 'Escape') pin(null);
    else if (ARROW[k]) { const t = nearest(id, ARROW[k][0], ARROW[k][1]); if (t) { e.preventDefault(); nodeEl[t].focus(); } }
  });
  panel.addEventListener('click', e => { const b = e.target.closest('[data-go]'); if (b) pin(b.dataset.go, { center: true }); });

  /* ---------- key, zoom buttons, views ---------- */
  const chips = [...document.querySelectorAll('.chip[data-kind]')];
  function keys() { chips.forEach(c => c.setAttribute('aria-pressed', String(c.dataset.kind === kindFilter))); }
  chips.forEach(c => {
    c.querySelector('b').textContent = count[c.dataset.kind] || 0;
    c.addEventListener('click', () => {
      kindFilter = kindFilter === c.dataset.kind ? null : c.dataset.kind;
      dropSearch();
      pinned = null; hovered = null; setHash(null); keys(); paint(); show(); setView('map');
    });
  });
  $('zoom-in').addEventListener('click', () => zoomBy(1.35));
  $('zoom-out').addEventListener('click', () => zoomBy(1 / 1.35));
  $('zoom-fit').addEventListener('click', () => { touched = false; fit(true); });

  const main = $('main'), list = $('list'), listIn = $('list-in');
  let listBuilt = false;
  function buildList() {
    const groups = [['op', 'Open'], ['ci', 'Cited, not checked here'], ['as', 'Assumed'], ['pr', 'Checked by machine'], ['ax', 'Axioms'], ['setting', 'Setting']];
    listIn.innerHTML = '<p class="found" id="found" hidden></p>' + groups.map(gr => {
      const items = order.filter(n => n.k === gr[0]);
      return `<section data-n="${items.length}"><h2><span class="sw ${gr[0]}"></span><span>${gr[1]} <span class="n">(${items.length})</span></span></h2>` + items.map(n =>
        `<article class="item${RECENT.some(r => r.id === n.id) ? ' fresh' : ''}" data-id="${n.id}"><div class="meta">${pill(n)}<span class="step">${esc(stepOf(n))}</span></div><h3>${esc(n.t)}</h3><p>${esc(n.x)}</p>` +
        (n.g ? `<p class="given">${esc(n.g)}</p>` : '') + (n.k === 'pr' ? `<p class="note">${esc(chain(n))}</p>` : '') +
        `<button type="button" class="show" data-go="${n.id}">Show on the map</button></article>`).join('') + '</section>';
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
  function setView(v) {
    const isList = v === 'list';
    if (isList && !listBuilt) buildList();
    if (isList) closeHits();
    main.hidden = isList; list.hidden = !isList;
    $('view-map').setAttribute('aria-pressed', String(!isList));
    $('view-list').setAttribute('aria-pressed', String(isList));
    if (!isList && !touched) fit(false);
  }
  $('view-map').addEventListener('click', () => setView('map'));
  $('view-list').addEventListener('click', () => setView('list'));
  list.addEventListener('click', e => {
    const b = e.target.closest('[data-go]'); if (!b) return;
    setView('map'); pin(b.dataset.go); center(b.dataset.go, false);
  });

  /* ---------- search ---------- */
  const qIn = $('q'), hitsEl = $('hits'), qClear = $('q-clear'), qStatus = $('q-status'), searchBox = $('search'), bar = $('bar');
  const coarse = window.matchMedia ? window.matchMedia('(pointer: coarse)') : { matches: false };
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
    n: n, id: fold(n.id), t: fold(n.t), s: fold(stepOf(n) + ' ' + KIND[n.k]),
    x: fold(n.x.replace(TEX, ' ')), g: fold((n.g || '').replace(TEX, ' ')),
    tex: fold(((n.x + ' ' + (n.g || '')).match(TEX) || []).join(' ') + ' ' + (n.eq || '') + ' ' + (n.math || '')),
    src: (n.src || []).map(sourceOf).filter(r => r.s).map(r => ({
      s: r.s, f: fold(r.s.a + ' ' + r.s.t + ' ' + r.s.y)
    })),
    lean: (n.lean || []).map(ref => {
      const i = ref.indexOf(':'), file = ref.slice(0, i) + '.lean', name = ref.slice(i + 1);
      return { file: file, name: name, f: fold(file + ' ' + name) };
    })
  }));
  let hits = [], terms = [], searchSet = null, active = -1, blurTimer = 0;
  /* Every word of the query must occur somewhere in a box. A match in the name counts most. */
  function find(q) {
    const ts = fold(q).split(/\s+/).filter(Boolean).slice(0, 8);
    if (!ts.length) return null;
    const out = [];
    index.forEach(e => {
      let score = 0, loose = null;
      for (const t of ts) {
        let v, w;
        const i = e.t.indexOf(t);
        if (e.id === t) { v = 100; w = 'id'; }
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
        else return;
        score += v;
        if (!loose && (w === 'x' || w === 'g' || w === 'lean' || w === 'src')) loose = { w: w, t: t };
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
    if (h.loose.w === 'lean') {
      const l = h.e.lean.find(l2 => l2.f.includes(h.loose.t));
      return l ? `<span class="hit-x lean">${markUp(l.file, terms)} ${markUp(l.name, terms)}</span>` : '';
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
    return `<li class="hit" role="option" id="hit-${i}" data-hit="${i}" aria-selected="false"><span class="dot ${n.k}"></span><span class="hit-t">${markUp(n.t, terms)}</span>` +
      `<span class="hit-k">${esc(KIND[n.k])}${step ? ' · ' + esc(step) : ''}</span>${why(h)}</li>`;
  }
  const tally = () => (hits.length ? many(hits.length, 'box matches', 'boxes match') : 'No box matches') + ' “' + qIn.value.trim() + '”.';
  function results() {
    panel.innerHTML = `<h2>Search</h2><p>${esc(tally())}${hits.length ? (hits.length === 1 ? ' It is' : ' They are') + ' lit on the map.' : ''}</p>` +
      (hits.length ? `<div class="chips">${hits.map(h => link(h.n)).join('')}</div><p class="note">Pick a box to read it. Clear the search to see the whole map again.</p>`
        : '<p class="note">Try a shorter word, a name such as Maxwell, or the name of a Lean theorem.</p>');
    panel.scrollTop = 0;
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
      : '<li class="hits-more" role="presentation">No box matches. Try a shorter word.</li>';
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
    closeHits(); pin(h.n.id, { center: true });
    if (coarse.matches) qIn.blur();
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
  function openSearch() { bar.classList.add('searching'); qIn.focus(); qIn.select(); }
  qIn.addEventListener('input', runSearch);
  qIn.addEventListener('focus', () => { clearTimeout(blurTimer); bar.classList.add('searching'); drawHits(); });
  qIn.addEventListener('blur', () => {
    blurTimer = setTimeout(() => { closeHits(); if (hovered) hover(null); if (!qIn.value) bar.classList.remove('searching'); }, 160);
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
    e.preventDefault(); openSearch();
  });

  /* ---------- color modes ---------- */
  /* Status is the default look. Another mode fills each box from the blue ramp in map.css
     (--ramp-0 is near zero, --ramp-n steps) and keeps the outlines, so the status still reads.
     A box with no value keeps the plain surface. The mode is kept in the URL as ?color=. */
  const MODEL = window.MapModel ? window.MapModel.build({ nodes: NODES, links: LINKS, layout: { compute: () => L },
    sources: SOURCES, status: window.MAP_STATUS || {} }) : null;
  const DEBT_SAY = { as: ['assumed', 'assumed'], ci: ['cited', 'cited'], op: ['open', 'open'],
    arrow: ['arrow without a Lean proof', 'arrows without a Lean proof'] };
  const dayOf = (v, time) => new Date(v).toLocaleString('en-US', time
    ? { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' } : { month: 'short', day: 'numeric', year: 'numeric' });
  const COLOR = {
    unproved: { label: 'Unproved above', none: '', value: i => i.debts.length, end: String,
      say: (i, v) => {
        if (!v) return 'none';
        const c = {}; i.debts.forEach(d => { c[d.type] = (c[d.type] || 0) + 1; });
        return v + ' (' + Object.keys(DEBT_SAY).filter(t => c[t]).map(t => c[t] + ' ' + DEBT_SAY[t][c[t] === 1 ? 0 : 1]).join(', ') + ')';
      } },
    published: { label: 'First published', none: 'no cited work',
      value: i => { const y = parseInt(i.year, 10); return isFinite(y) ? y : null; }, end: String,
      say: (i, v) => v == null ? 'no cited work' : v + ', ' + i.works[0].a },
    checked: { label: 'First checked', none: 'not checked',
      value: i => { const t = i.firstChecked ? Date.parse(i.firstChecked) : NaN; return isFinite(t) ? t : null; },
      end: (v, same) => dayOf(v, same).replace(/, \d{4}$/, ''), say: (i, v) => v == null ? 'not checked by machine' : dayOf(v) },
    lean: { label: 'Lean size', none: 'no Lean name', value: i => i.theorems || null, end: String,
      say: (i, v) => v == null ? 'no Lean name' : many(v, 'Lean name', 'Lean names') }
  };
  let colorMode = 'status';
  const colorBin = {}, colorBox = $('color'), colorSel = $('color-mode'), colorKey = $('color-key');
  function colorLine(n) {
    const m = COLOR[colorMode];
    if (!m || !MODEL) return '';
    const i = MODEL.info[n.id], v = m.value(i), q = colorBin[n.id];
    const sw = q == null ? '<i class="none"></i>' : `<i style="background:var(--ramp-${q})"></i>`;
    return `<p class="cval">${sw}<span><b>${esc(m.label)}:</b> ${esc(m.say(i, v))}</span></p>`;
  }
  const rampN = () => clamp(parseInt(getComputedStyle(document.documentElement).getPropertyValue('--ramp-n'), 10) || 5, 2, 9);
  function paintColor() {
    const m = MODEL && COLOR[colorMode];
    Object.keys(colorBin).forEach(id => { delete colorBin[id]; });
    NODES.forEach(n => {
      const g = nodeEl[n.id];
      g.classList.remove('val', 'empty'); g.style.removeProperty('--cfill'); g.style.removeProperty('--cink');
    });
    if (!m) { world.removeAttribute('data-color'); colorKey.hidden = true; colorKey.innerHTML = ''; return; }
    world.setAttribute('data-color', colorMode);
    const steps = rampN(), vals = NODES.map(n => m.value(MODEL.info[n.id]));
    const have = vals.filter(v => v != null).sort((a, b) => a - b), spans = [];
    /* Equal-count steps: a value's step is the share of boxes below it, so equal values share a step. */
    const stepFor = v => { let below = 0; while (below < have.length && have[below] < v) below++; return Math.min(steps - 1, Math.floor(below / have.length * steps)); };
    NODES.forEach((n, j) => {
      const v = vals[j], g = nodeEl[n.id];
      if (v == null) { g.classList.add('empty'); return; }
      const q = stepFor(v), s = spans[q] || (spans[q] = [v, v]);
      s[0] = Math.min(s[0], v); s[1] = Math.max(s[1], v);
      colorBin[n.id] = q; g.classList.add('val');
      g.style.setProperty('--cfill', `var(--ramp-${q})`); g.style.setProperty('--cink', `var(--ramp-ink-${q})`);
    });
    const lo = have[0], hi = have[have.length - 1], same = have.length && dayOf(lo) === dayOf(hi);
    const end = v => m.end(v, same);
    let k = '';
    if (have.length) {
      k += `<span class="end">${esc(end(lo))}</span><span class="ramp">`;
      for (let q = 0; q < steps; q++) {
        const s = spans[q], t = !s ? 'No box' : s[0] === s[1] ? end(s[0]) : end(s[0]) + ' to ' + end(s[1]);
        k += `<i style="background:var(--ramp-${q})" title="${esc(t)}"></i>`;
      }
      k += `</span><span class="end">${esc(end(hi))}</span>`;
    }
    if (have.length < NODES.length) k += `<span class="none"><i></i>${esc(m.none)}</span>`;
    colorKey.innerHTML = k; colorKey.hidden = false;
    colorKey.setAttribute('aria-label', m.label + (have.length ? ', from ' + end(lo) + ' in the lightest step to ' + end(hi) + ' in the deepest' : '') +
      (have.length < NODES.length ? '. A plain box: ' + m.none + '.' : '.'));
  }
  function setColor(mode, write) {
    colorMode = MODEL && COLOR[mode] ? mode : 'status';
    colorSel.value = colorMode;
    paintColor();
    if (hovered || pinned) info(hovered || pinned);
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
  if (darkQuery && darkQuery.addEventListener) darkQuery.addEventListener('change', paintColor);
  if (window.MutationObserver) new MutationObserver(paintColor).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  setColor(new URLSearchParams(location.search).get('color'), false);

  /* ---------- start ---------- */
  function fromHash(animate) {
    const id = decodeURIComponent((location.hash || '').slice(1));
    if (byId[id]) { pinned = id; paint(); show(); center(id, animate); return true; }
    return false;
  }
  if (window.ResizeObserver) new ResizeObserver(() => { if (!touched) fit(false); else { hold(); apply(); } }).observe(svg);
  window.addEventListener('hashchange', () => { if (!fromHash(true) && pinned) pin(null); });
  keys(); paint();
  if (!fromHash(false)) { fit(false); intro(); }
  if (document.fonts) document.fonts.ready.then(() => { detailKey = ''; apply(); });
})();
