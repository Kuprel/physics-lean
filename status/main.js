/* Builds each registered chart and its table view.
   ?theme=dark|light sets the theme; ?only=id renders one chart (for screenshots). */
(function () {
  'use strict';
  const K = window.StatusKit, P = window.StatusPage;
  const params = new URLSearchParams(location.search);
  if (/^(dark|light)$/.test(params.get('theme') || '')) document.documentElement.dataset.theme = params.get('theme');

  function proofSummary(model, status) {
    const top = document.querySelector('.top'), info = top.querySelector('.build-info');
    const revision = status.proofAudit?.snapshot;
    const format = n => n.toLocaleString('en-US');
    const totals = window.MAP_LEAN;
    if (totals) {
      info.append(format(totals.theorems) + ' named proofs in ' + format(totals.files) + ' Lean files');
      if (revision) info.append(' · ', K.el('a', {
        href: 'https://github.com/Kuprel/physics-lean/commit/' + revision, text: 'Revision ' + revision.slice(0, 7)
      }));
      info.hidden = false;
    }
    const added = model.results.filter(n => status.generated && status.firstChecked?.[n.id] === status.generated)
      .sort((a, b) => a.code.localeCompare(b.code, 'en', { numeric: true }));
    if (!added.length || added.length === model.results.length) return;
    const list = K.el('ul');
    for (const n of added) {
      const items = status.proofAudit.results[n.id].inputs;
      const inputs = K.el('span', { class: 'recent-inputs' });
      for (const tag of items) {
        const source = model.byId[tag.toLowerCase()];
        inputs.append(K.el('a', { href: K.mapLink(source.id), text: tag, title: source.t }));
      }
      if (!items.length) inputs.textContent = n.solved ? 'Solved' : 'Math';
      const title = K.el('a', { href: K.mapLink(n.id), title: n.t },
        [K.el('b', { text: n.code }), ' ', n.n || n.t]);
      list.append(K.el('li', {}, [title, inputs]));
    }
    top.append(K.el('aside', { class: 'recent-proofs', 'aria-label': 'New on the map' }, [
      K.el('h2', { text: 'New on the map · ' + added.length }), list
    ]));
  }

  function boot() {
    const status = window.MAP_STATUS || { history: [], firstChecked: {}, leanAxioms: {}, modules: [] };
    const latest = status.history?.at(-1);
    const model = window.MapModel.build({ nodes: window.MAP_NODES || [], links: window.MAP_LINKS || {},
      layout: window.MapLayout, sources: window.MAP_SOURCES || {}, status });
    const deck = document.querySelector('.top .deck');
    const open = model.nodes.filter(n => n.k === 'op');
    const solved = model.results.filter(n => n.solved);
    const groups = [
      [window.MapIds.codeRange(model.nodes, 'M'), 'Math', '?results=standard#axioms'],
      [window.MapIds.codeRange(model.nodes, 'P'), 'Physics', '?results=strict#axioms'],
      [window.MapIds.codeRange(solved, 'U'), solved.length + ' solved', '?results=solved#axioms'],
      [window.MapIds.codeRange(open, 'U'), open.length + ' unsolved', '../#research/unsolved']
    ];
    const codes = groups.flatMap(([range, title, href]) => {
      if (!range) return [];
      return [K.el('a', { href, text: title + ' ' + range }), ' · '];
    });
    deck.append(K.el('br'), ...codes, K.el('a', { href: '../#theorems', text: 'Lean theorem index' }));
    if (latest?.todoProofs && latest.todoCritical != null) {
      const pure = latest.todoSolvedPure || 0;
      const sections = [
        ['proofs/critical', 'Critical Path', latest.todoCritical],
        ['proofs/assumptions', 'Assumptions', latest.todoAssumptions],
        ['proofs/solved-pure', 'Math Solved', pure],
        ['proofs/solved', 'Physics Solved', latest.todoOtherSolved - pure]
      ];
      for (const [path, title, count] of sections) if (count)
        deck.append(' · ', K.el('a', { href: '../#' + path, text: title + ' (' + count + ')' }));
    }
    const ctx = { model, status, sources: window.MAP_SOURCES || {}, kit: K };
    window.STATUS_CTX = ctx;
    proofSummary(model, status);

    const only = params.get('only');
    const list = P.sections.slice().sort((a, b) => a.order - b.order)
      .filter(s => only ? s.id === only : s.id !== 'unlock' || model.debts.length);
    const toc = document.getElementById('toc'), main = document.getElementById('main');
    const jump = K.el('select', { 'aria-label': 'Jump to section' });
    jump.add(new Option('Jump to a section…', ''));
    toc.append(jump);
    /* title and lede may be strings or functions of ctx; they are recomputed on every draw. */
    const val = (v, c) => typeof v === 'function' ? v(c) : v;
    const views = list.map((s, k) => {
      const link = K.el('a', { href: '#' + s.id, text: s.short || val(s.title, ctx) });
      /* the charts above the one a reader jumps to are drawn first, so nothing above it moves */
      link.addEventListener('click', () => drawUpTo(k));
      toc.append(link);
      jump.add(new Option(link.textContent, s.id));
      const chart = K.el('div', { class: 'chart' });
      const tableWrap = K.el('div', { class: 'tablewrap', hidden: '' });
      const toggle = K.el('button', { class: 'btn', type: 'button', 'aria-pressed': 'false', text: s.tableLabel || 'Table', hidden: '' });
      const sec = K.el('section', { class: 'viz', id: s.id, 'aria-labelledby': s.id + '-h' }, [
        K.el('header', {}, [K.el('div', {}, [K.el('div', { class: 'chapter', text: link.textContent }),
          K.el('h2', { id: s.id + '-h' })]),
          K.el('div', { class: 'controls' }, [toggle])]),
        K.el('p', { class: 'lede' }),
        K.el('p', { class: 'scroll-note', hidden: '', text: 'Scroll sideways for more columns. The row names stay in place.' }),
        chart, tableWrap,
        s.how ? K.el('p', { class: 'how', html: s.how }) : null]);
      main.append(sec);
      K.rove(chart);
      const v = { s, k, sec, link, chart, tableWrap, toggle, controls: sec.querySelector('.controls'), h2: sec.querySelector('h2'),
        lede: sec.querySelector('.lede'), drawn: false, out: null, tableFor: null };
      toggle.addEventListener('click', () => {
        const on = toggle.getAttribute('aria-pressed') !== 'true';
        toggle.setAttribute('aria-pressed', String(on));
        if (on) table(v);
        chart.hidden = on; tableWrap.hidden = !on;
        checkWidth(v);
      });
      return v;
    });
    jump.addEventListener('change', () => {
      const v = views.find(v => v.s.id === jump.value);
      if (v) { v.link.click(); v.sec.scrollIntoView(); }
    });
    function sizeNavigation() {
      main.style.setProperty('--toc-height', toc.offsetHeight + 'px');
    }
    sizeNavigation();
    if ('ResizeObserver' in window) new ResizeObserver(sizeNavigation).observe(toc);
    function current() {
      const index = views.reduce((i, v) => v.sec.getBoundingClientRect().top <= toc.offsetHeight + 24 ? v.k : i, -1);
      views.forEach(v => {
        if (v.k === index) v.link.setAttribute('aria-current', 'location');
        else v.link.removeAttribute('aria-current');
      });
      jump.selectedIndex = index + 1;
    }
    function checkWidth(v) {
      const grid = v.chart.querySelector('.matrix-scroll');
      const wide = grid && !v.chart.hidden && grid.scrollWidth > grid.clientWidth + 1;
      if (grid) grid.tabIndex = wide ? 0 : -1;
      v.sec.querySelector('.scroll-note').hidden = !wide;
    }
    /* The table view is built when it is first shown, and again after the chart is redrawn. */
    function table(v) {
      if (v.tableFor === v.out) return;
      v.tableWrap.textContent = '';
      if (v.out && v.out.columns) v.tableWrap.append(K.table(v.out.columns, v.out.rows));
      v.tableFor = v.out;
    }
    const cfg = (v) => Object.assign({ width: v.chart.clientWidth || v.sec.querySelector('header').clientWidth || 900,
      controls: v.controls, redraw: () => drawOne(v) }, ctx);
    function heads() {
      views.forEach(v => {
        try {
          const c = cfg(v);
          v.h2.textContent = val(v.s.title, c);
          v.lede.innerHTML = val(v.s.lede, c);
        } catch (err) { console.error(err); }
      });
    }
    function drawOne(v) {
      v.chart.textContent = '';
      v.drawn = true;
      try {
        const c = cfg(v);
        v.h2.textContent = val(v.s.title, c);
        v.lede.innerHTML = val(v.s.lede, c);
        const out = v.s.render(v.chart, c);
        v.out = out && out.columns ? out : null;
        v.toggle.hidden = !v.out;
        if (v.toggle.getAttribute('aria-pressed') === 'true') table(v);
        checkWidth(v);
      } catch (err) {
        v.chart.append(K.el('p', { class: 'error', text: 'This chart failed to draw: ' + (err && err.stack || err) }));
        console.error(err);
      }
    }
    /* Charts are drawn in page order as they come near the screen: each draw fills in every chart above,
       so a chart never grows above what the reader is looking at, and the charts far below cost nothing
       until they are reached. */
    function drawUpTo(k) { views.forEach(v => { if (v.k <= k && !v.drawn) drawOne(v); }); }
    const io = 'IntersectionObserver' in window ? new IntersectionObserver(entries => {
      let k = -1;
      entries.forEach(e => { if (e.isIntersecting) k = Math.max(k, views.find(v => v.sec === e.target).k); });
      if (k >= 0) drawUpTo(k);
    }, { rootMargin: '800px 0px' }) : null;
    heads();
    /* A reload or a Back/Forward visit restores the old scroll position before the charts above it would be
       drawn, so there every chart is drawn at once and the reader comes back to the same place. */
    const nav = ((performance.getEntriesByType && performance.getEntriesByType('navigation')[0]) || {}).type;
    if (nav === 'reload' || nav === 'back_forward') drawUpTo(views.length - 1);
    if (location.hash) {
      const at = views.findIndex(v => v.s.id === location.hash.slice(1));
      if (at >= 0) drawUpTo(at);
    }
    if (io) views.forEach(v => io.observe(v.sec)); else drawUpTo(views.length - 1);
    addEventListener('beforeprint', () => drawUpTo(views.length - 1));
    /* A redraw keeps to the charts already drawn; the rest take the new width when they are reached. */
    function draw() { heads(); views.forEach(v => { if (v.drawn) drawOne(v); }); current(); }
    let lastW = innerWidth, timer = 0;
    addEventListener('resize', () => {
      if (innerWidth === lastW) return;
      lastW = innerWidth; clearTimeout(timer); timer = setTimeout(draw, 150);
    });
    matchMedia('(prefers-color-scheme: dark)').addEventListener('change', draw);
    new MutationObserver(draw).observe(document.documentElement, { attributeFilter: ['data-theme'] });
    addEventListener('scroll', () => { K.tip.hide(); current(); }, { passive: true });
    current();
    if (location.hash) { const t = document.getElementById(location.hash.slice(1)); if (t) t.scrollIntoView(); }
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot); else boot();
})();
