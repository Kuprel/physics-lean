/* A small kit shared by the charts of the status page. Each chart is a file status/viz-*.js that calls
   StatusPage.add({ id, order, title, lede, how, render(el, ctx) }). title and lede are strings or functions of
   ctx, recomputed on every draw. render draws into el and may return { columns, rows } for the table view.
   ctx = { model, status, sources, kit, width, controls }. */
(function () {
  'use strict';
  const NS = 'http://www.w3.org/2000/svg';
  const css = name => getComputedStyle(document.documentElement).getPropertyValue(name).trim();

  /* Status categories, in the fixed order used for color everywhere on the page. */
  const CATS = {
    checked: { label: 'Checked by machine', color: '--c-checked', wash: '--c-checked-wash', outline: 'solid' },
    assumed: { label: 'Assumed', color: '--c-assumed', wash: '--c-assumed-wash', outline: 'dashed' },
    cited: { label: 'Cited', color: '--c-cited', wash: '--c-cited-wash', outline: 'dotted' },
    open: { label: 'Open', color: '--c-open', wash: '--c-open-wash', outline: 'dashed' },
    arrow: { label: 'Arrow without a Lean proof', color: '--c-arrow', wash: '--c-arrow-wash', outline: 'solid' },
    axiom: { label: 'Axiom', color: '--c-axiom', wash: '--c-axiom', outline: 'solid' }
  };
  /* The category of a box (by kind) and of a debt (by type). */
  const boxCat = k => ({ pr: 'checked', as: 'assumed', ci: 'cited', op: 'open', ax: 'axiom', setting: 'axiom' })[k] || 'checked';
  const debtCat = t => ({ as: 'assumed', ci: 'cited', op: 'open', arrow: 'arrow' })[t];
  const color = cat => css(CATS[cat].color);
  const wash = cat => css(CATS[cat].wash);

  function el(tag, attrs, kids) {
    const e = document.createElement(tag);
    for (const k in attrs || {}) {
      if (attrs[k] == null || attrs[k] === false) continue;
      if (k === 'text') e.textContent = attrs[k];
      else if (k === 'html') e.innerHTML = attrs[k];
      else if (k.startsWith('on')) e.addEventListener(k.slice(2), attrs[k]);
      else e.setAttribute(k, attrs[k]);
    }
    (kids || []).forEach(c => c != null && e.append(c));
    // HTML map links in the subject lists, axiom key and alternative tables.
    // SVG marks supply their own titles, counts and dependency information.
    if (tag === 'a' && attrs.href?.startsWith('../#')) {
      const id = attrs.href.slice(4), boxes = window.STATUS_CTX?.model.byId;
      if (boxes && Object.hasOwn(boxes, id)) {
        e.setAttribute('aria-description', 'Map ID ' + id);
        hover(e, () => mapTitle(boxes[id].t, id));
      }
    }
    return e;
  }
  function svg(tag, attrs, kids) {
    const e = document.createElementNS(NS, tag);
    for (const k in attrs || {}) {
      if (attrs[k] == null || attrs[k] === false) continue;
      if (k === 'text') e.textContent = attrs[k];
      else if (k.startsWith('on')) e.addEventListener(k.slice(2), attrs[k]);
      else e.setAttribute(k, attrs[k]);
    }
    (kids || []).forEach(c => c != null && e.append(c));
    return e;
  }
  const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c =>
    ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]);

  /* One tooltip for the page. show(evt, html) places it near the pointer or the focused element. */
  let tipEl = null;
  const tip = {
    show(evt, html) {
      if (!tipEl) { tipEl = el('div', { class: 'tip', role: 'tooltip' }); document.body.append(tipEl); }
      tipEl.innerHTML = html;
      tipEl.classList.add('on');
      tip.move(evt);
    },
    move(evt) {
      if (!tipEl) return;
      let x, y;
      if (evt && evt.clientX != null && !(evt.type === 'focus' || evt.type === 'focusin')) { x = evt.clientX; y = evt.clientY; }
      else if (evt && evt.target && evt.target.getBoundingClientRect) {
        const r = evt.target.getBoundingClientRect(); x = r.right; y = r.top;
      } else return;
      const w = tipEl.offsetWidth, h = tipEl.offsetHeight, pad = 14;
      let left = x + pad, top = y + pad;
      if (left + w > innerWidth - 8) left = x - w - pad;
      if (top + h > innerHeight - 8) top = y - h - pad;
      tipEl.style.left = Math.max(8, left) + 'px';
      tipEl.style.top = Math.max(8, top) + 'px';
    },
    hide() { if (tipEl) tipEl.classList.remove('on'); }
  };
  /* Wire hover and keyboard focus on a mark to the tooltip. With opts.live the content is recomputed
     from the event on every pointer move (for crosshairs and other marks whose content follows the pointer). */
  function hover(node, html, onEnter, onLeave, opts) {
    const content = typeof html === 'function' ? html : () => html;
    const live = opts && opts.live;
    /* Chrome puts any SVG element with a focus listener in the tab order. A mark that was not given a
       tabindex or a link on purpose is for the pointer only (the Table view has its numbers), so keep it out. */
    if (node instanceof SVGElement && !node.hasAttribute('tabindex') && !(node.tagName.toLowerCase() === 'a' && node.hasAttribute('href')))
      node.setAttribute('tabindex', '-1');
    node.addEventListener('mouseenter', e => { tip.show(e, content(e)); onEnter && onEnter(e); });
    node.addEventListener('mousemove', e => { if (live) { tip.show(e, content(e)); onEnter && onEnter(e); } else tip.move(e); });
    node.addEventListener('mouseleave', e => { tip.hide(); onLeave && onLeave(e); });
    node.addEventListener('focus', e => { tip.show(e, content(e)); onEnter && onEnter(e); });
    node.addEventListener('blur', e => { tip.hide(); onLeave && onLeave(e); });
  }
  const tipRow = (k, v, cat) => `<div class="row"><span class="k">${cat ? `<i class="sw" style="background:${color(cat)}"></i>` : ''}${esc(k)}</span><span>${esc(v)}</span></div>`;

  function mapTitle(title, ...ids) {
    const label = ids.length > 1 ? 'Link ID' : 'Map ID';
    return '<b>' + esc(title) + '</b><div class="map-id">' + label + ' <code>' + esc(ids.join('>')) + '</code></div>';
  }

  /* A legend: items { label, cat?, color?, shape?: box|dashed|dotted|dot|ring|line, count? }. */
  function legend(items) {
    const root = el('div', { class: 'legend' });
    items.forEach(it => {
      const c = it.color || (it.cat ? color(it.cat) : 'currentColor');
      const shape = it.shape || (it.cat ? ({ dashed: 'dashed', dotted: 'dotted' })[CATS[it.cat].outline] || 'box' : 'box');
      const sw = el('span', { class: 'sw ' + shape, 'aria-hidden': 'true' });
      sw.style.color = c;
      if (it.fill !== false && shape !== 'ring' && shape !== 'line') sw.style.background = it.fillColor || c;
      root.append(el('span', { class: 'item' }, [sw, el('span', { html: esc(it.label) + (it.count != null ? ` <b>${esc(it.count)}</b>` : '') })]));
    });
    return root;
  }
  /* A legend for the sequential ramp. */
  function rampLegend(lo, hi, steps) {
    const r = el('span', { class: 'ramp' });
    r.append(el('span', { text: lo }));
    (steps || RAMP).forEach(v => { const i = el('i'); i.style.background = css(v); r.append(i); });
    r.append(el('span', { text: hi }));
    return el('div', { class: 'legend' }, [r]);
  }
  const RAMP = ['--seq-0', '--seq-1', '--seq-2', '--seq-3', '--seq-4', '--seq-5', '--seq-6'];
  /* Sequential color for t in [0, 1]; the dark mode ramp is already reversed in the tokens. */
  const ramp = t => css(RAMP[Math.max(0, Math.min(RAMP.length - 1, Math.round(t * (RAMP.length - 1))))]);

  /* A data table: columns { key, label, num?, nowrap?, fmt?(value,row), link?(row), links?(row) }.
     links(row) returns a list for a cell that names several things: { href, text } is a link and a string is
     plain text; two links in a row are joined by '; '. An empty list falls back to the cell's value. */
  function table(columns, rows) {
    const t = el('table', { class: 'data' });
    t.append(el('thead', {}, [el('tr', {}, columns.map(c => el('th', { class: c.num ? 'num' : null, scope: 'col', text: c.label })))]));
    const body = el('tbody');
    rows.forEach(r => {
      body.append(el('tr', {}, columns.map(c => {
        const v = c.fmt ? c.fmt(r[c.key], r) : r[c.key];
        const td = el('td', { class: [c.num ? 'num' : '', c.nowrap ? 'nowrap' : ''].join(' ').trim() || null });
        const many = c.links ? c.links(r) || [] : [];
        if (many.length) many.forEach((l, i) => {
          if (typeof l === 'string') { td.append(l); return; }
          if (i && typeof many[i - 1] !== 'string') td.append('; ');
          td.append(el('a', { href: l.href, text: l.text }));
        });
        else if (c.link && c.link(r)) td.append(el('a', { href: c.link(r), text: v == null ? '' : String(v) }));
        else td.textContent = v == null ? '' : String(v);
        return td;
      })));
    });
    t.append(body);
    return t;
  }

  /* Text measure and wrap for SVG labels. */
  const ctx2d = document.createElement('canvas').getContext('2d');
  function measure(text, font) { ctx2d.font = font || '11px ' + css('--font-display'); return ctx2d.measureText(text).width; }
  function wrap(text, width, font) {
    const words = String(text).split(/\s+/), lines = [];
    let line = '';
    words.forEach(w => {
      const next = line ? line + ' ' + w : w;
      if (measure(next, font) > width && line) { lines.push(line); line = w; } else line = next;
    });
    if (line) lines.push(line);
    return lines;
  }
  function clip(text, width, font) {
    if (measure(text, font) <= width) return text;
    let s = String(text);
    while (s.length > 1 && measure(s + '…', font) > width) s = s.slice(0, -1);
    return s.replace(/\s+$/, '') + '…';
  }

  /* One tab stop per drawing. In an SVG with several links or focusable marks, Tab enters once (at the
     mark last visited) and the arrow keys move between the marks in page order; Home and End jump to the
     ends. The SVG is a named group, so each mark keeps its own name for a screen reader, and the Table view
     still lists every link. rove(root) watches root, so a chart that redraws itself stays wired. */
  const FOCUS = 'a[href], [tabindex]';
  const roveItems = s => [...s.querySelectorAll(FOCUS)]
    .filter(e => e.hasAttribute('data-rove') || e.getAttribute('tabindex') !== '-1');
  function roveSetup(s) {
    const items = roveItems(s);
    if (!items.length) return;
    /* role=img would hide the marks inside from assistive technology while the keyboard still stops on them */
    if (!s.getAttribute('role') || s.getAttribute('role') === 'img') s.setAttribute('role', 'group');
    items.forEach(e => {
      e.setAttribute('data-rove', '');
      if (!e.getAttribute('role') && e.tagName.toLowerCase() !== 'a' && e.getAttribute('aria-label'))
        e.setAttribute('role', e.querySelector(FOCUS) ? 'group' : 'img');
    });
    if (items.length < 2) return;
    const cur = items.includes(s.roveAt) ? s.roveAt : items[0];
    items.forEach(e => e.setAttribute('tabindex', e === cur ? '0' : '-1'));
    if (!s.hasAttribute('data-rove-hint')) {
      s.setAttribute('data-rove-hint', '');
      const label = s.getAttribute('aria-label');
      s.setAttribute('aria-label', (label ? label.replace(/\.?\s*$/, '. ') : '') +
        'Use the arrow keys to move between its ' + items.length + ' parts.');
    }
  }
  function rove(root) {
    const scan = () => root.querySelectorAll('svg').forEach(roveSetup);
    new MutationObserver(scan).observe(root, { childList: true, subtree: true });
    const where = e => {
      const s = e.target.closest ? e.target.closest('svg') : null;
      if (!s || !root.contains(s)) return null;
      const items = roveItems(s), i = items.indexOf(e.target);
      return i < 0 || items.length < 2 ? null : { s, items, i };
    };
    root.addEventListener('keydown', e => {
      if (e.defaultPrevented || e.altKey || e.ctrlKey || e.metaKey) return;
      const w = where(e);
      if (!w) return;
      const last = w.items.length - 1;
      const j = { ArrowRight: w.i + 1, ArrowDown: w.i + 1, ArrowLeft: w.i - 1, ArrowUp: w.i - 1, Home: 0, End: last }[e.key];
      if (j == null) return;
      e.preventDefault();
      w.items[Math.max(0, Math.min(last, j))].focus();
    });
    root.addEventListener('focusin', e => {
      const w = where(e);
      if (!w) return;
      w.s.roveAt = e.target;
      w.items.forEach(x => x.setAttribute('tabindex', x === e.target ? '0' : '-1'));
    });
    scan();
  }

  const mapLink = id => '../#' + encodeURIComponent(id);
  const fmtDate = iso => new Date(iso).toLocaleString(undefined, { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' });
  const fmtDay = iso => new Date(iso).toLocaleDateString(undefined, { month: 'short', day: 'numeric', year: 'numeric' });
  const plural = (n, one, many) => n + ' ' + (n === 1 ? one : many);
  /* Nice ticks for a linear scale. */
  function ticks(lo, hi, count) {
    const span = hi - lo || 1, step0 = span / Math.max(1, count || 5), mag = Math.pow(10, Math.floor(Math.log10(step0)));
    const step = [1, 2, 5, 10].map(m => m * mag).find(s => s >= step0) || 10 * mag;
    const out = [];
    for (let v = Math.ceil(lo / step) * step; v <= hi + 1e-9; v += step) out.push(+v.toFixed(10));
    return out;
  }
  const scale = (d0, d1, r0, r1) => v => r0 + (v - d0) / ((d1 - d0) || 1) * (r1 - r0);

  window.StatusKit = { NS, css, CATS, boxCat, debtCat, color, wash, el, svg, esc, tip, hover, tipRow, mapTitle, legend,
    rampLegend, ramp, RAMP, table, rove, measure, wrap, clip, mapLink, fmtDate, fmtDay, plural, ticks, scale };
  const sections = [];
  window.StatusPage = { add(s) { sections.push(s); }, sections };
})();
