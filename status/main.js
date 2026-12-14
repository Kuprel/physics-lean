/* Builds the status page: the tiles, then each registered chart with its table view.
   ?theme=dark|light sets the theme; ?only=id renders one chart (for screenshots). */
(function () {
  'use strict';
  const K = window.StatusKit, P = window.StatusPage;
  const params = new URLSearchParams(location.search);
  if (/^(dark|light)$/.test(params.get('theme') || '')) document.documentElement.dataset.theme = params.get('theme');

  function boot() {
    const status = window.MAP_STATUS || { history: [], firstChecked: {}, leanAxioms: {}, modules: [] };
    const model = window.MapModel.build({ nodes: window.MAP_NODES || [], links: window.MAP_LINKS || {},
      layout: window.MapLayout, sources: window.MAP_SOURCES || {}, status });
    const ctx = { model, status, sources: window.MAP_SOURCES || {}, kit: K };
    window.STATUS_CTX = ctx;

    const last = status.history[status.history.length - 1] || {};
    const lean = window.MAP_LEAN && window.MAP_LEAN.theorems != null ? window.MAP_LEAN : last;
    if (status.generated) document.getElementById('stamp').textContent =
      'Counted from the map and the Lean library on ' + K.fmtDay(status.generated) + '.';
    const c = model.counts, bk = c.byKind;
    const tiles = [
      [c.results, 'of ' + c.boxes, 'boxes are results checked by machine'],
      [c.whole, '', 'results have a route above them with nothing assumed, cited or open (filled boxes on the map)'],
      [c.strict, '', 'results also have such a route with a Lean proof on every arrow'],
      [bk.proof || 0, 'of ' + c.arrows, 'arrows have a Lean proof; ' + (bk.premise || 0) + ' more are stated premises'],
      /* The Lean totals come from formal.js when it is loaded, so this tile and the map's note show one number. */
      [lean.theorems != null ? lean.theorems.toLocaleString() : '?', '', 'Lean theorems in ' + (lean.files || '?') + ' files'],
      [last.todoOpen != null ? last.todoOpen : '?', 'open', 'items left on the list of things to prove' +
        (last.todoDone != null ? '; ' + last.todoDone + ' done' : '')]
    ];
    const tileRoot = document.getElementById('tiles');
    tiles.forEach(([v, small, label]) => tileRoot.append(K.el('div', { class: 'tile' }, [
      K.el('div', { class: 'v', html: K.esc(v) + (small ? ` <small>${K.esc(small)}</small>` : '') }),
      K.el('div', { class: 'l', text: label })])));

    const only = params.get('only');
    const list = P.sections.slice().sort((a, b) => a.order - b.order).filter(s => !only || s.id === only);
    const toc = document.getElementById('toc'), main = document.getElementById('main');
    /* title and lede may be strings or functions of ctx; they are recomputed on every draw. */
    const val = (v, c) => typeof v === 'function' ? v(c) : v;
    const views = list.map((s, k) => {
      const link = K.el('a', { href: '#' + s.id, text: s.short || val(s.title, ctx) });
      /* the charts above the one a reader jumps to are drawn first, so nothing above it moves */
      link.addEventListener('click', () => drawUpTo(k));
      toc.append(link);
      const chart = K.el('div', { class: 'chart' });
      const tableWrap = K.el('div', { class: 'tablewrap', hidden: '' });
      const toggle = K.el('button', { class: 'btn', type: 'button', 'aria-pressed': 'false', text: 'Table', hidden: '' });
      const sec = K.el('section', { class: 'viz', id: s.id, 'aria-labelledby': s.id + '-h' }, [
        K.el('header', {}, [K.el('div', {}, [K.el('h2', { id: s.id + '-h' })]),
          K.el('div', { class: 'controls' }, [toggle])]),
        K.el('p', { class: 'lede' }), chart, tableWrap,
        s.how ? K.el('p', { class: 'how', html: s.how }) : null]);
      main.append(sec);
      K.rove(chart);
      const v = { s, k, sec, chart, tableWrap, toggle, controls: sec.querySelector('.controls'), h2: sec.querySelector('h2'),
        lede: sec.querySelector('.lede'), drawn: false, out: null, tableFor: null };
      toggle.addEventListener('click', () => {
        const on = toggle.getAttribute('aria-pressed') !== 'true';
        toggle.setAttribute('aria-pressed', String(on));
        if (on) table(v);
        chart.hidden = on; tableWrap.hidden = !on;
      });
      return v;
    });
    /* The table view is built when it is first shown, and again after the chart is redrawn. */
    function table(v) {
      if (v.tableFor === v.out) return;
      v.tableWrap.textContent = '';
      if (v.out && v.out.columns) v.tableWrap.append(K.table(v.out.columns, v.out.rows));
      v.tableFor = v.out;
    }
    const cfg = (v) => Object.assign({ width: v.chart.clientWidth || 900, controls: v.controls }, ctx);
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
    function draw() { heads(); views.forEach(v => { if (v.drawn) drawOne(v); }); }
    let lastW = innerWidth, timer = 0;
    addEventListener('resize', () => {
      if (Math.abs(innerWidth - lastW) < 24) return;
      lastW = innerWidth; clearTimeout(timer); timer = setTimeout(draw, 150);
    });
    matchMedia('(prefers-color-scheme: dark)').addEventListener('change', draw);
    if (location.hash) { const t = document.getElementById(location.hash.slice(1)); if (t) t.scrollIntoView(); }
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot); else boot();
})();
