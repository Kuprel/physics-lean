/* What each result of the proof map still rests on. Shared by the map and the status page.

   A result is a box checked by machine. Its debts are everything above it that is not yet a
   machine-checked step from the nine axioms:
     - a box above it that is assumed, cited or open, and
     - an arrow above it that Lean does not check: an arrow between two checked boxes with no
       proof path in the compiled Lean proofs, or a dependency argued only in words.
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
      return { key: e.from + '>' + e.to, from: e.from, to: e.to, words: !!e.words, kind: ev.kind,
        path: ev.path || null };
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
    const info = {};
    nodes.forEach(n => {
      const u = upstream(n.id);
      const debts = [];
      u.boxes.forEach(id => {
        const m = byId[id];
        if (m && (m.k === 'as' || m.k === 'ci' || m.k === 'op'))
          debts.push(debtFor('box:' + id, () => ({ key: 'box:' + id, type: m.k, id: id, label: m.t,
            node: m, blocks: [], frees: [], freesWhole: [] })));
      });
      u.arrows.forEach(e => {
        if (e.kind === 'missing' || e.kind === 'context' || e.kind === 'unknown')
          debts.push(debtFor('arrow:' + e.key, () => ({ key: 'arrow:' + e.key, type: 'arrow', sub: e.kind,
            edge: e, label: (byId[e.from] || {}).t + ' → ' + (byId[e.to] || {}).t, blocks: [], frees: [] })));
      });
      const boxDebts = debts.filter(d => d.type !== 'arrow');
      info[n.id] = {
        part: partOf(n), ancestors: u.boxes, arrowsAbove: u.arrows, descendants: downstream(n.id),
        debts: debts,
        /* the map's filled box: nothing assumed, cited or open above it */
        whole: n.k === 'pr' && !boxDebts.length,
        /* stricter: every arrow above it is checked by Lean too */
        strict: n.k === 'pr' && !debts.length
      };
    });
    const results = nodes.filter(n => n.k === 'pr');
    /* blocks: the results that rest on a debt. frees: the results for which it is the only debt,
       so settling it alone makes them rest on the axioms through Lean-checked steps. freesWhole: the
       results for which it is the only box assumed, cited or open above, so settling it alone fills
       their box on the map. */
    results.forEach(n => {
      const ds = info[n.id].debts, boxes = ds.filter(d => d.type !== 'arrow');
      ds.forEach(d => d.blocks.push(n.id));
      if (ds.length === 1) ds[0].frees.push(n.id);
      if (boxes.length === 1) boxes[0].freesWhole.push(n.id);
    });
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

    return {
      nodes, byId, edges, up, down, info, results, debts, PARTS, DEBT_TYPES, LINK_KINDS, partOf,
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
