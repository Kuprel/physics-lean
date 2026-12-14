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
    if (status.generated) document.getElementById('stamp').textContent =
      'Counted from the map and the Lean library on ' + K.fmtDay(status.generated) + '.';
    const c = model.counts, bk = c.byKind;
    const tiles = [
      [c.results, 'of ' + c.boxes, 'boxes are results checked by machine'],
      [c.whole, '', 'results rest on nothing assumed, cited or open (filled boxes on the map)'],
      [c.strict, '', 'results also have a Lean proof on every arrow above them'],
      [bk.proof || 0, 'of ' + c.arrows, 'arrows have a Lean proof; ' + (bk.premise || 0) + ' more are stated premises'],
      [last.theorems != null ? last.theorems.toLocaleString() : '?', '', 'Lean theorems in ' + (last.files || '?') + ' files'],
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
    const views = list.map(s => {
      toc.append(K.el('a', { href: '#' + s.id, text: s.short || val(s.title, ctx) }));
      const chart = K.el('div', { class: 'chart' });
      const tableWrap = K.el('div', { class: 'tablewrap', hidden: '' });
      const toggle = K.el('button', { class: 'btn', type: 'button', 'aria-pressed': 'false', text: 'Table' });
      const sec = K.el('section', { class: 'viz', id: s.id, 'aria-labelledby': s.id + '-h' }, [
        K.el('header', {}, [K.el('div', {}, [K.el('h2', { id: s.id + '-h' })]),
          K.el('div', { class: 'controls' }, [toggle])]),
        K.el('p', { class: 'lede' }), chart, tableWrap,
        s.how ? K.el('p', { class: 'how', html: s.how }) : null]);
      main.append(sec);
      toggle.addEventListener('click', () => {
        const on = toggle.getAttribute('aria-pressed') !== 'true';
        toggle.setAttribute('aria-pressed', String(on));
        chart.hidden = on; tableWrap.hidden = !on;
      });
      return { s, chart, tableWrap, toggle, controls: sec.querySelector('.controls'), h2: sec.querySelector('h2'),
        lede: sec.querySelector('.lede') };
    });
    function draw() {
      views.forEach(v => {
        v.chart.textContent = '';
        try {
          const c = Object.assign({ width: v.chart.clientWidth || 900, controls: v.controls }, ctx);
          v.h2.textContent = val(v.s.title, c);
          v.lede.innerHTML = val(v.s.lede, c);
          const out = v.s.render(v.chart, c);
          v.tableWrap.textContent = '';
          v.toggle.hidden = !(out && out.columns);
          if (out && out.columns) v.tableWrap.append(K.table(out.columns, out.rows));
        } catch (err) {
          v.chart.append(K.el('p', { class: 'error', text: 'This chart failed to draw: ' + (err && err.stack || err) }));
          console.error(err);
        }
      });
    }
    draw();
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
