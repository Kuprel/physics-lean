/* What each result of the proof map still rests on. Shared by the map and the status page.

   A result is a box checked by machine. Its debts are everything above it that is not yet a
   machine-checked step from the 26 sources:
     - a box above it that is assumed, cited or open, and
     - an arrow above it that Lean does not check: an arrow between two checked boxes with no
       proof path in the compiled Lean proofs, or a dependency argued only in words.
   The ledger distinguishes required inputs from those used on only some routes.
   Blue requires a Lean path to a numbered premise. Green requires a
   separate review of the statement for physical or model assumptions.
   Both follow checked dependencies. A versioned source snapshot can
   precede the full per-theorem logical audit.
   Usage: MapModel.build({ nodes, links, layout, sources, status }) after the data files load. */
(function (root) {
  'use strict';

  /* The parts of the derivation, in reading order. */
  const PARTS = [
    { key: 'axioms', label: 'Axioms' },
    { key: 'math', label: 'Mathematical foundations' },
    { key: 'one', label: 'Part one: quantum theory (Steps 1 to 5)' },
    { key: 'two', label: 'Part two: particles, forces and gravity (Steps 6 to 11)' },
    { key: 'edge', label: 'The edge: horizons and the area bound' },
    { key: 'ads', label: 'Anti-de Sitter space' },
    { key: 'open', label: 'Open problems' }
  ];
  function partOf(n) {
    const s = n.s || '';
    if (n.k === 'ax' || n.k === 'logic') return 'axioms';
    if (s === 'Mathematics') return 'math';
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
    logical: { label: 'Standard Lean foundation', cat: 'checked' },
    numerical: { label: 'Numerical input', cat: 'numerical' },
    proof: { label: 'Lean proof', cat: 'checked' },
    premise: { label: 'Stated premise', cat: 'premise' },
    cited: { label: 'Cited', cat: 'cited' },
    open: { label: 'Open', cat: 'open' },
    missing: { label: 'No Lean proof yet', cat: 'arrow' },
    context: { label: 'Argued in words', cat: 'arrow' },
    unmatched: { label: 'Unmatched premise', cat: 'arrow' },
    unknown: { label: 'Not indexed', cat: 'arrow' }
  };

  // Lean's logical audit checks an implication as a whole. It cannot by
  // itself tell us whether an input is a physical or model assumption.
  const STANDARD = ['propext', 'Classical.choice', 'Quot.sound'];
  const snapshot = sha => typeof sha === 'string' && /^[a-f0-9]{40}$/.test(sha);
  const verified = e => ['proof', 'premise', 'logical'].includes(e.kind);
  function proofStatus(n, audit, inputs, complete) {
    if (n.k !== 'pr') return n.k;
    const result = audit?.results?.[n.id];
    if (!complete || !Array.isArray(inputs) || !result || !Number.isInteger(result.count) || result.count < 1 ||
        (!(snapshot(audit.snapshot) && result.logical === null) &&
          (!Number.isInteger(result.logical) || result.logical < 0 || result.logical > 7)) ||
        !Array.isArray(audit.standard) || audit.standard.length !== STANDARD.length ||
        !STANDARD.every((a, i) => audit.standard[i] === a)) return 'pr';
    if (inputs.length) return inputs.every(id => /^a(?:[1-9]|1\d|2[0-6])-/.test(id)) ? 'strict' : 'pr';
    return typeof result.review === 'string' && result.review.trim() &&
      n.mathReview?.note === result.review ? 'standard' : 'pr';
  }

  function build(opts) {
    const nodes = opts.nodes || [], links = opts.links || {}, sources = opts.sources || {};
    const status = opts.status || {};
    const byId = {};
    nodes.forEach(n => { byId[n.id] = n; });
    const L = opts.layout.compute(nodes);
    const edges = L.edges.map(e => {
      const ev = links[e.from + '>' + e.to] || { kind: 'unknown' };
      const hasPath = Array.isArray(ev.path) && ev.path.length >= 2;
      const sourceLink = snapshot(ev.snapshot) && (!status.proofAudit || ev.snapshot === status.proofAudit.snapshot) &&
        ev.axioms === undefined && byId[e.from]?.k === 'logic' && !!byId[e.to]?.mathReview?.note;
      const kind = ev.kind === 'logical' && !sourceLink && (!Array.isArray(ev.axioms) || ev.axioms.some(a => !STANDARD.includes(a))) ? 'unknown' :
        ev.kind === 'premise' && !hasPath ? 'unmatched' :
        ev.kind === 'proof' && !hasPath ? 'missing' : ev.kind;
      // A link can support a different theorem on the same box. Keep its
      // inputs visible without attributing them to the selected proof.
      const main = byId[e.to]?.mainProof;
      const viaHelper = status.axiomPaths?.[e.to]?.[e.from]?.[0] === main;
      const otherProof = !!main && (kind === 'proof' || kind === 'premise') &&
        ev.callers?.length > 0 && !ev.callers.includes(main) && !viaHelper;
      const breaks = ev.breaks || [];
      return { key: e.from + '>' + e.to, from: e.from, to: e.to, words: !!e.words, kind,
        path: ev.path || null, otherProof, breaks, dotted: otherProof || breaks.length > 0 };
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
    const unproven = edges.filter(e => !verified(e));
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
      const routes = (up[id] || []).filter(e => !e.otherProof).map(e => {
        const route = new Set([...needed(e.from), ...edgeDebts[e.key]]);
        if (extraLinks.has(e.key)) route.add(extraLinks.get(e.key).key);
        return route;
      });
      let s;
      if (alt(id) && routes.length) s = routes.reduce((a, b) => new Set([...a].filter(k => b.has(k))));
      else { s = new Set(); routes.forEach(r => r.forEach(k => s.add(k))); }
      return (needMemo[id] = s);
    }
    const info = {};
    nodes.forEach(n => {
      const u = upstream(n.id);
      /* every debt on some route above, in the order boxes then arrows */
      const above = [];
      u.boxes.forEach(id => { if (debtIndex['box:' + id]) above.push(debtIndex['box:' + id]); });
      u.arrows.forEach(e => { if (debtIndex['arrow:' + e.key]) above.push(debtIndex['arrow:' + e.key]); });
      const need = needed(n.id);
      // The Lean proof can reach an axiom without a direct map arrow.
      // Standalone maps without an index can still show a matched direct premise.
      const leanAxioms = status.leanAxioms?.[n.id] ?? (up[n.id] || [])
        .filter(e => e.kind === 'premise' && (!n.mainProof || e.path[0] === n.mainProof))
        .map(e => e.from).filter(id => byId[id]?.k === 'ax');
      const hasFoundation = leanAxioms.length > 0 &&
        leanAxioms.every(id => byId[id]?.k === 'ax');
      const checked = [...u.arrows].every(verified);
      const whole = n.k === 'pr' && !above.some(d => d.type !== 'arrow');
      const kind = proofStatus(n, status.proofAudit, status.leanAxioms?.[n.id],
        whole && checked && (!leanAxioms.length || hasFoundation));
      info[n.id] = {
        part: partOf(n), ancestors: u.boxes, arrowsAbove: u.arrows, descendants: downstream(n.id),
        /* the debts that hold it back: those on every route above it */
        debts: above.filter(d => need.has(d.key)),
        /* debts on some routes above it but not all; empty unless a box with alternatives is above */
        someRoutes: above.filter(d => !need.has(d.key)),
        leanAxioms, axiomPaths: status.axiomPaths?.[n.id] || {}, hasFoundation, whole,
        strict: whole && hasFoundation && checked, proofStatus: kind,
        _above: above
      };
    });
    const results = nodes.filter(n => n.k === 'pr');
    // Color is a property of the entire box. Every displayed branch counts,
    // including an alternative proof and a link to a different listed theorem.
    // Take the initial gray set first so the result is independent of data order.
    const gray = new Set();
    for (const n of results) {
      const i = info[n.id];
      if (i.proofStatus === 'standard' && [...i.ancestors].some(id => byId[id]?.k === 'ax' || info[id]?.hasFoundation))
        i.proofStatus = 'pr';
      if (i.proofStatus === 'pr') gray.add(n.id);
    }
    for (const n of results) {
      const i = info[n.id];
      i.grayInputs = [...i.ancestors].filter(id => gray.has(id));
      if (i.grayInputs.length) i.proofStatus = 'pr';
    }
    // The ledger counts checked paths separately from the color of the box.
    results.forEach(n => {
      const i = info[n.id];
      i.debts.forEach(d => d.blocks.push(n.id));
      const inputs = i._above.filter(d => d.type !== 'arrow');
      if (inputs.length === 1) inputs[0].freesWhole.push(n.id);
      if (i.hasFoundation && i._above.length === 1 &&
          ![...i.arrowsAbove].some(e => extraLinks.has(e.key)))
        i._above[0].frees.push(n.id);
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
      info[n.id].theorems = (n.lean || []).length;
    });

    /* Keep cited claims on their own rows even when their individual links
       have checked Lean paths. Only unverified links get separate columns. */
    function ledger({ listedOnly = false } = {}) {
      // Restrict the display only. Proof colors use the entire dependency graph.
      const listed = listedOnly ? new Set(status.assumptionIds) : null;
      const visible = d => !listed || d.type !== 'as' || listed.has(d.id);
      const targets = new Set(unproven.map(e => e.to));
      const rows = nodes.filter(n => n.k === 'pr' || n.k === 'ci' || targets.has(n.id)).map(n => {
        const i = info[n.id], required = needed(n.id);
        const marks = i.debts.filter(visible), some = i.someRoutes.filter(visible);
        for (const e of i.arrowsAbove) {
          const column = extraLinks.get(e.key);
          if (column) (required.has(column.key) ? marks : some).push(column);
        }
        return { n, marks, some, done: i.strict };
      });
      return { columns: [...debts.filter(visible), ...extraLinks.values()], rows };
    }

    return {
      nodes, byId, edges, up, down, info, results, debts, unproven, ledger, PARTS, DEBT_TYPES, LINK_KINDS, partOf,
      axioms: nodes.filter(n => n.k === 'ax'),
      counts: {
        boxes: nodes.length,
        results: results.length,
        whole: results.filter(n => info[n.id].whole).length,
        strict: results.filter(n => info[n.id].strict).length,
        standard: results.filter(n => info[n.id].proofStatus === 'standard').length,
        numbered: results.filter(n => info[n.id].proofStatus === 'strict').length,
        other: results.filter(n => info[n.id].proofStatus === 'pr').length,
        arrows: edges.length,
        byKind: edges.reduce((c, e) => { c[e.kind] = (c[e.kind] || 0) + 1; return c; }, {})
      }
    };
  }

  const api = { build, PARTS, DEBT_TYPES, LINK_KINDS, partOf, STANDARD };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.MapModel = api;
})(typeof window !== 'undefined' ? window : globalThis);
