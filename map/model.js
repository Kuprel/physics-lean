/* What each result of the proof map still rests on. Shared by the map and the status page.

   A result is a box checked by machine. Its debts are everything above it that is not yet a
   machine-checked step from the nine axioms:
     - a box above it that is assumed, cited or open, and
     - an arrow above it that Lean does not check: an arrow between two checked boxes with no
       proof path in the compiled Lean proofs, or a dependency argued only in words.
   A box marked alternatives (such as H) follows from any one of its premises, so each arrow into it
   is a separate route. A debt holds such a box back only if every route rests on it, and the box is
   whole or strict as soon as one route is. Boxes below inherit this: a debt holds a box back when it
   lies on every way of reaching the box from the axioms.
   Usage: MapModel.build({ nodes, links, layout, sources, status }) after the data files load. */
(function (root) {
  'use strict';

  /* The parts of the derivation, in reading order. */
  const PARTS = [
    { key: 'axioms', label: 'Axioms' },
    { key: 'one', label: 'Part one: quantum theory (Steps 1 to 5)' },
    { key: 'two', label: 'Part two: particles, forces and gravity (Steps 6 to 11)' },
    { key: 'edge', label: 'The edge: horizons and the area bound' },
    { key: 'ads', label: 'Anti-de Sitter space' },
    { key: 'open', label: 'Open problems' }
  ];
  function partOf(n) {
    const s = n.s || '';
    if (n.k === 'ax' || n.k === 'setting') return 'axioms';
    if (n.k === 'op' || s === 'Open') return 'open';
    if (/AdS/.test(s)) return 'ads';
    const m = s.match(/Steps? (\d+)/);
    if (m) return +m[1] <= 5 ? 'one' : 'two';
    if (/edge/.test(s)) return 'edge';
    if (/experiment/.test(s)) return 'two';
    return 'edge';
  }

  /* The types of debt, in the fixed order used for color and for grouping everywhere. */
  const DEBT_TYPES = [
    { key: 'as', label: 'Assumed', note: 'a box taken as given' },
    { key: 'ci', label: 'Cited', note: 'a result taken from the literature' },
    { key: 'op', label: 'Open', note: 'an open question' },
    { key: 'arrow', label: 'Arrow without a Lean proof', note: 'a step Lean does not check yet' }
  ];
  /* Arrow kinds from formal.js, and the status category each one is drawn in. */
  const LINK_KINDS = {
    proof: { label: 'Lean proof', cat: 'checked' },
    premise: { label: 'Stated premise', cat: 'premise' },
    cited: { label: 'Cited', cat: 'cited' },
    open: { label: 'Open', cat: 'open' },
    missing: { label: 'No Lean proof yet', cat: 'arrow' },
    context: { label: 'Argued in words', cat: 'arrow' },
    unmatched: { label: 'Unmatched premise', cat: 'arrow' },
    unknown: { label: 'Not indexed', cat: 'arrow' }
  };

  function build(opts) {
    const nodes = opts.nodes || [], links = opts.links || {}, sources = opts.sources || {};
    const status = opts.status || {};
    const byId = {};
    nodes.forEach(n => { byId[n.id] = n; });
    const L = opts.layout.compute(nodes);
    const edges = L.edges.map(e => {
      const ev = links[e.from + '>' + e.to] || { kind: 'unknown' };
      const hasPath = Array.isArray(ev.path) && ev.path.length >= 2;
      const kind = ev.kind === 'premise' && !hasPath ? 'unmatched' :
        ev.kind === 'proof' && !hasPath ? 'missing' : ev.kind;
      return { key: e.from + '>' + e.to, from: e.from, to: e.to, words: !!e.words, kind, path: ev.path || null };
    });
    const up = {}, down = {};
    edges.forEach(e => { (up[e.to] = up[e.to] || []).push(e); (down[e.from] = down[e.from] || []).push(e); });

    /* Everything above a box: the boxes and the arrows on any path into it. */
    function upstream(id) {
      const boxes = new Set(), arrows = new Set(), stack = [id];
      while (stack.length) {
        for (const e of up[stack.pop()] || []) {
          arrows.add(e);
          if (!boxes.has(e.from)) { boxes.add(e.from); stack.push(e.from); }
        }
      }
      return { boxes, arrows };
    }
    function downstream(id) {
      const boxes = new Set(), stack = [id];
      while (stack.length) {
        for (const e of down[stack.pop()] || []) {
          if (!boxes.has(e.to)) { boxes.add(e.to); stack.push(e.to); }
        }
      }
      return boxes;
    }

    const debtIndex = {};
    function debtFor(key, make) { return debtIndex[key] || (debtIndex[key] = make()); }
    /* The debts one arrow adds on top of what its source box rests on: the source box, if assumed,
       cited or open, and the arrow itself, if Lean does not check it. */
    const edgeDebts = {};
    edges.forEach(e => {
      const ks = [], m = byId[e.from];
      if (m && (m.k === 'as' || m.k === 'ci' || m.k === 'op')) {
        ks.push('box:' + m.id);
        debtFor('box:' + m.id, () => ({ key: 'box:' + m.id, type: m.k, id: m.id, label: m.t,
          node: m, blocks: [], frees: [], freesWhole: [] }));
      }
      if (LINK_KINDS[e.kind]?.cat === 'arrow') {
        ks.push('arrow:' + e.key);
        debtFor('arrow:' + e.key, () => ({ key: 'arrow:' + e.key, type: 'arrow', sub: e.kind,
          edge: e, label: (byId[e.from] || {}).t + ' → ' + (byId[e.to] || {}).t, blocks: [], frees: [] }));
      }
      edgeDebts[e.key] = ks;
    });
    // Open and cited links get columns too. Keep them separate from the
    // debts above so the map still counts the underlying input only once.
    const unproven = edges.filter(e => e.kind !== 'proof' && e.kind !== 'premise');
    const extraLinks = new Map();
    for (const e of unproven) {
      const key = 'arrow:' + e.key;
      if (!debtIndex[key]) extraLinks.set(e.key, { key, type: 'arrow', sub: e.kind, edge: e,
        label: byId[e.from].t + ' → ' + byId[e.to].t });
    }
    const alt = id => !!(byId[id] && byId[id].alternatives);
    /* The debts every way of reaching a box rests on. Each arrow in is one route: an ordinary box
       needs all of its routes, so their debts add up; a box with alternatives needs only one, so
       only the debts its routes share count. The map runs downward, so the recursion ends. */
    const needMemo = {};
    function needed(id) {
      if (needMemo[id]) return needMemo[id];
      needMemo[id] = new Set();
      const routes = (up[id] || []).map(e => {
        const route = new Set([...needed(e.from), ...edgeDebts[e.key]]);
        if (extraLinks.has(e.key)) route.add(extraLinks.get(e.key).key);
        return route;
      });
      let s;
      if (alt(id) && routes.length) s = routes.reduce((a, b) => new Set([...a].filter(k => b.has(k))));
      else { s = new Set(); routes.forEach(r => r.forEach(k => s.add(k))); }
      return (needMemo[id] = s);
    }
    /* Whether a box is reached from the axioms once the debts that pass settled() are settled. */
    function clearWith(settled) {
      const memo = {};
      const ok = id => {
        if (id in memo) return memo[id];
        memo[id] = false;
        const routes = (up[id] || []).map(e => edgeDebts[e.key].every(settled) && ok(e.from));
        return (memo[id] = !routes.length ? true : alt(id) ? routes.some(Boolean) : routes.every(Boolean));
      };
      return ok;
    }
    const isArrow = k => k.startsWith('arrow:');
    const clearAll = clearWith(() => false), clearBoxes = clearWith(isArrow);
    const info = {};
    nodes.forEach(n => {
      const u = upstream(n.id);
      /* every debt on some route above, in the order boxes then arrows */
      const above = [];
      u.boxes.forEach(id => { if (debtIndex['box:' + id]) above.push(debtIndex['box:' + id]); });
      u.arrows.forEach(e => { if (debtIndex['arrow:' + e.key]) above.push(debtIndex['arrow:' + e.key]); });
      const need = needed(n.id);
      info[n.id] = {
        part: partOf(n), ancestors: u.boxes, arrowsAbove: u.arrows, descendants: downstream(n.id),
        /* the debts that hold it back: those on every route above it */
        debts: above.filter(d => need.has(d.key)),
        /* debts on some routes above it but not all; empty unless a box with alternatives is above */
        someRoutes: above.filter(d => !need.has(d.key)),
        /* the map's filled box: some route above it rests on nothing assumed, cited or open */
        whole: n.k === 'pr' && clearBoxes(n.id),
        /* stricter: on that route every arrow is checked by Lean too */
        strict: n.k === 'pr' && clearAll(n.id),
        _above: above
      };
    });
    const results = nodes.filter(n => n.k === 'pr');
    /* blocks: the results that rest on a debt on every route. frees: the results that settling it
       alone would bring down to the axioms through Lean-checked steps. freesWhole: the results whose
       box settling it alone would fill on the map. Without alternatives above a result, frees and
       freesWhole are the results for which it is the only debt, or the only box debt. */
    results.forEach(n => {
      const i = info[n.id];
      i.debts.forEach(d => d.blocks.push(n.id));
      i._above.forEach(d => {
        if (!i.strict && clearWith(k => k === d.key)(n.id)) d.frees.push(n.id);
        if (d.type !== 'arrow' && !i.whole && clearWith(k => k === d.key || isArrow(k))(n.id))
          d.freesWhole.push(n.id);
      });
    });
    nodes.forEach(n => { delete info[n.id]._above; });
    const typeRank = {}; DEBT_TYPES.forEach((t, i) => { typeRank[t.key] = i; });
    const debts = Object.values(debtIndex).sort((p, q) =>
      typeRank[p.type] - typeRank[q.type] || q.blocks.length - p.blocks.length || p.label.localeCompare(q.label));

    /* The original publication of a box: the first work it cites. */
    function sourceOf(ref) {
      const i = ref.indexOf('#');
      return sources[i < 0 ? ref : ref.slice(0, i)] || null;
    }
    nodes.forEach(n => {
      const works = (n.src || []).map(sourceOf).filter(Boolean);
      info[n.id].works = works;
      info[n.id].year = works.length ? works[0].y : null;
      info[n.id].firstChecked = (status.firstChecked || {})[n.id] || null;
      info[n.id].leanAxioms = (status.leanAxioms || {})[n.id] || [];
      info[n.id].theorems = (n.lean || []).length;
    });

    /* Each link gets a column, even when its destination is outside the Lean
       results. The same route intersection as the proof map determines which
       cells are required, including below alternative derivations such as H. */
    function ledger() {
      const targets = new Set(unproven.map(e => e.to));
      const rows = nodes.filter(n => n.k === 'pr' || targets.has(n.id)).map(n => {
        const i = info[n.id], required = needed(n.id);
        const marks = i.debts.slice(), some = i.someRoutes.slice();
        for (const e of i.arrowsAbove) {
          const column = extraLinks.get(e.key);
          if (column) (required.has(column.key) ? marks : some).push(column);
        }
        return { n, marks, some, done: i.strict };
      });
      return { columns: [...debts, ...extraLinks.values()], rows };
    }

    return {
      nodes, byId, edges, up, down, info, results, debts, unproven, ledger, PARTS, DEBT_TYPES, LINK_KINDS, partOf,
      axioms: nodes.filter(n => n.k === 'ax'),
      counts: {
        boxes: nodes.length,
        results: results.length,
        whole: results.filter(n => info[n.id].whole).length,
        strict: results.filter(n => info[n.id].strict).length,
        arrows: edges.length,
        byKind: edges.reduce((c, e) => { c[e.kind] = (c[e.kind] || 0) + 1; return c; }, {})
      }
    };
  }

  const api = { build, PARTS, DEBT_TYPES, LINK_KINDS, partOf };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.MapModel = api;
})(typeof window !== 'undefined' ? window : globalThis);
