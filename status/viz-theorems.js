/* Theorem audit. Each row gives the logical axioms and the separately
   traced physical inputs. Only selected proofs have map codes. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const fmt = n => n.toLocaleString('en-US');
  const pageSize = 25;
  const { lean, reader } = window.ProofLinks;
  const controls = new WeakMap();

  function readAudit(model) {
    const audit = window.MAP_THEOREM_AUDIT;
    const catalogue = window.MAP_THEOREMS;
    if (!audit || !catalogue?.length || !audit.numbered || !Array.isArray(audit.standard) ||
        audit.standard.join() !== window.MapModel.STANDARD.join() ||
        audit.logical?.length !== catalogue.length || !/^[0-7]+$/.test(audit.logical)) return null;
    const selected = new Map(model.results.map(n => [n.mainProof, n]));
    const retired = new Map(Object.entries(window.MapIds.archived).map(([id, [ref, title]]) =>
      [ref, id + ' ' + title]));
    const rows = catalogue.map(([ref, line], i) => {
      const [module, name] = ref.split(':');
      const { direct = [], via = [] } = audit.numbered[ref] || {};
      const node = selected.get(ref), others = (node?.unnamed?.laws || []).map(id => id.toUpperCase());
      return { ref, name, module, line, direct, via, others, node, mask: +audit.logical[i],
        experimental: [...direct, ...via].some(tag => tag.startsWith('E')),
        search: [ref, node?.t, node?.id, retired.get(ref), ...direct, ...via].join(' ').toLowerCase(),
        url: lean(module + '.lean', line, audit.snapshot) };
    });
    return { rows, standard: audit.standard };
  }

  function exportRows(rows, names) {
    const csv = [['Theorem', 'Module', 'Line', 'Logical axioms', 'In argument types', 'Other dependencies',
      'Under other names', 'Map code', 'Source']];
    for (const r of rows) csv.push([r.name, r.module, r.line, names(r.mask).join(' '),
      r.direct.join(' '), r.via.join(' '), r.others.join(' '), r.node?.code || '', r.url]);
    const text = csv.map(row => row.map(v => '"' + String(v).replaceAll('"', '""') + '"').join(',')).join('\r\n');
    const href = URL.createObjectURL(new Blob([text], { type: 'text/csv;charset=utf-8' }));
    const a = K.el('a', { href, download: 'lean-theorem-axioms.csv' });
    a.click();
    setTimeout(() => URL.revokeObjectURL(href), 1000);
  }

  function directory({ rows, standard }, model) {
    const params = new URLSearchParams(location.search);
    const names = mask => standard.filter((_, i) => mask & (1 << i));
    const axes = new Map([...model.axioms, ...model.constants].map(n => [n.code, n]));
    const direct = rows.filter(r => r.direct.length).length;
    const via = rows.filter(r => !r.direct.length && r.via.length).length;
    const filters = [
      ['reviewed', 'Math on the map', rows.filter(r => r.node?.code.startsWith('M')).length],
      ['physics', 'Physics on the map', rows.filter(r => r.node?.code.startsWith('P')).length],
      ['solved', 'Solved questions', rows.filter(r => r.node?.solved).length],
      ['math', 'All proofs in lean/math', rows.filter(r => r.module.startsWith('math/')).length],
      ['experimental', 'With experimental conditions', rows.filter(r => r.experimental).length],
      ['none', 'No physical input recorded', rows.length - direct - via],
      ['any', 'Any physical input', direct + via],
      ['direct', 'In argument types', direct],
      ['via', 'Outside argument types only', via],
      ['all', 'All theorems', rows.length]
    ];
    const root = K.el('div', { class: 'theorem-directory' });
    const search = K.el('input', { type: 'search', value: params.get('theorem') || '',
      placeholder: 'Find a theorem, module, M, P or U code', 'aria-label': 'Search by theorem, module, M, P or U code', spellcheck: 'false' });
    const route = K.el('select', { 'aria-label': 'Physical inputs' });
    for (const [value, label, count] of filters) route.add(new Option(label + ' (' + fmt(count) + ')', value));
    const single = K.el('optgroup', { label: 'Physics axioms and constants' });
    for (const [label, n] of axes) {
      const count = rows.filter(r => r.direct.includes(label) || r.via.includes(label)).length;
      single.append(new Option(n.t + ' (' + fmt(count) + ')', label));
    }
    route.append(single);
    const logic = K.el('select', { 'aria-label': 'Exact set of logical axioms' });
    logic.add(new Option('Any standard subset', ''));
    const masks = new Map();
    for (const r of rows) masks.set(r.mask, (masks.get(r.mask) || 0) + 1);
    for (const mask of [...masks.keys()].sort((a, b) => b - a)) {
      const label = mask === 7 ? 'All three' : mask === 0 ? 'No logical axioms' : names(mask).join(' + ');
      logic.add(new Option(label + ' (' + fmt(masks.get(mask)) + ')', String(mask)));
    }
    for (const [input, key] of [[route, 'premise'], [logic, 'logical']])
      if ([...input.options].some(o => o.value === params.get(key))) input.value = params.get(key);

    const count = K.el('span', { class: 'proof-count', role: 'status' });
    const reset = K.el('button', { class: 'btn', type: 'button', text: 'Reset' });
    const download = K.el('button', { class: 'btn', type: 'button', text: 'Download CSV',
      title: 'Download all matching theorems, including other pages' });
    const prev = K.el('button', { class: 'btn', type: 'button', text: 'Previous' });
    const next = K.el('button', { class: 'btn', type: 'button', text: 'Next' });
    const pageNumber = K.el('input', { type: 'number', min: 1, 'aria-label': 'Page number' });
    const pages = K.el('span');
    const pager = K.el('div', { class: 'theorem-pages' }, [prev, K.el('label', {}, ['Page ', pageNumber]), pages, next]);
    const body = K.el('tbody');
    const table = K.el('table', { class: 'theorem-table', 'aria-label': 'Axioms of each named theorem or lemma' }, [
      K.el('thead', {}, [K.el('tr', {}, ['Theorem or lemma', 'Source', 'Logical axioms', 'Physical inputs']
        .map(label => K.el('th', { scope: 'col', text: label })))]), body]);
    const widen = K.el('button', { class: 'btn', type: 'button', text: 'Search all theorems' });
    const empty = K.el('p', { class: 'empty' }, ['No matching theorems. ', widen]);
    root.append(K.el('div', { class: 'proof-tools' }, [search, route, logic, reset, download]),
      K.el('div', { class: 'theorem-summary' }, [count, pager]), table, empty);
    let matches = [], page = 1;

    function show(requested) {
      const total = Math.ceil(matches.length / pageSize);
      page = Math.max(1, Math.min(total, Math.trunc(requested) || 1));
      const offset = (page - 1) * pageSize;
      const part = matches.slice(offset, offset + pageSize);
      pages.textContent = 'of ' + fmt(total);
      pageNumber.max = total;
      pageNumber.value = page;
      prev.disabled = page === 1;
      next.disabled = page >= total;
      pager.hidden = total < 2;
      download.disabled = !matches.length;
      reset.disabled = !search.value && !logic.value && route.value === 'reviewed';
      table.hidden = !matches.length;
      empty.hidden = !!matches.length;
      widen.hidden = route.value === 'all' && !logic.value;
      count.textContent = matches.length ? fmt(offset + 1) + '–' + fmt(offset + part.length) + ' of ' +
        fmt(matches.length) + (matches.length === 1 ? ' theorem' : ' theorems') : '0 theorems';
      const url = new URL(location.href);
      for (const [key, value] of [['theorem', search.value.trim()], ['logical', logic.value],
        ['premise', route.value === 'reviewed' ? '' : route.value], ['page', page > 1 ? page : '']]) {
        if (value) url.searchParams.set(key, value); else url.searchParams.delete(key);
      }
      if (url.protocol !== 'file:') history.replaceState(history.state, '', url);
      body.replaceChildren();
      for (const r of part) {
        const sources = K.el('td', { 'data-label': 'Physical inputs' });
        for (const [group, labels] of [['In arguments', r.direct], ['Other references', r.via], ['Under other names', r.others]]) {
          if (!labels.length) continue;
          const line = K.el('div', { class: 'theorem-inputs' }, [group]);
          for (const label of labels) {
            const n = axes.get(label);
            const condition = window.MAP_THEOREM_AUDIT.conditions[label];
            const href = n ? K.mapLink(n.id) : '../' + reader(condition.ref);
            line.append(K.el('a', { href, text: label, title: n ? n.t : condition.title }));
          }
          sources.append(line);
        }
        if (r.node) sources.append(K.el('a', {
          class: r.node.mathReview ? 'pure-proof' : 'map-ref', href: K.mapLink(r.node.id),
          text: r.node.code + ' · ' + r.node.n, title: r.node.t
        }));
        if (!sources.childElementCount) sources.textContent = 'No indexed path';
        body.append(K.el('tr', {}, [
          K.el('th', { scope: 'row' }, [K.el('a', { href: r.url, target: '_blank',
            rel: 'noopener noreferrer', title: 'View on GitHub', text: r.name })]),
          K.el('td', { 'data-label': 'Source' }, [K.el('a', { href: r.url, target: '_blank',
            rel: 'noopener noreferrer', title: 'View on GitHub', text: r.module + '.lean · ' + r.line + ' ↗' })]),
          K.el('td', { 'data-label': 'Logical axioms', text: names(r.mask).join(', ') || 'None' }), sources
        ]));
      }
    }
    function filter(start = 1, followCode = false) {
      const term = search.value.toLowerCase().trim();
      const words = term.split(/\s+/);
      const code = window.MapIds.resultCode(term);
      if (followCode && code && ['reviewed', 'physics', 'solved'].includes(route.value)) {
        route.value = { M: 'reviewed', P: 'physics', U: 'solved' }[code[0]];
      }
      const category = route.value;
      matches = rows.filter(r => {
        if (logic.value && String(r.mask) !== logic.value) return false;
        if (code ? r.node?.code !== code : !words.every(word => r.search.includes(word))) return false;
        if (category === 'reviewed') return r.node?.code.startsWith('M');
        if (category === 'solved') return !!r.node?.solved;
        if (category === 'physics') return r.node?.code.startsWith('P');
        if (category === 'math') return r.module.startsWith('math/');
        if (category === 'experimental') return r.experimental;
        if (category === 'none') return !r.direct.length && !r.via.length;
        if (category === 'any') return r.direct.length || r.via.length;
        if (category === 'direct') return r.direct.length;
        if (category === 'via') return !r.direct.length && r.via.length;
        return category === 'all' || r.direct.includes(category) || r.via.includes(category);
      });
      // A map link names a specific proof. Show it before longer names
      // that happen to start with the same text.
      const exact = term && matches.findIndex(r => r.ref.toLowerCase() === term || r.name.toLowerCase() === term);
      if (exact > 0) matches.unshift(...matches.splice(exact, 1));
      show(start);
    }
    search.oninput = () => filter(1, true);
    route.onchange = logic.onchange = () => filter();
    reset.onclick = () => { search.value = logic.value = ''; route.value = 'reviewed'; filter(); search.focus(); };
    widen.onclick = () => { route.value = 'all'; logic.value = ''; filter(); search.focus(); };
    prev.onclick = () => show(page - 1);
    next.onclick = () => show(page + 1);
    pageNumber.onchange = () => show(pageNumber.valueAsNumber);
    download.onclick = () => exportRows(matches, names);
    filter(+params.get('page'), !params.has('premise'));
    return root;
  }

  StatusPage.add({
    id: 'theorems', order: 7, short: 'Theorem audit',
    title: 'Logical axioms and numbered physical inputs of each theorem',
    lede() {
      const audit = window.MAP_THEOREM_AUDIT;
      if (!audit) return 'The per-theorem Lean audit is unavailable.';
      return 'Lean checked <strong>' + fmt(audit.logical.length) + '</strong> named theorems and lemmas using at most ' +
        '<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. ' +
        'The dependency audit finds numbered physical inputs in ' + fmt(Object.keys(audit.numbered).length) +
        ' statements or proofs. The list opens with the math results selected for the map.';
    },
    how: 'A marks a physics axiom, C a constant and E an experimental condition. ' +
      'The audit finds them by name in argument types, the conclusion, definitions or earlier proofs. ' +
      'Laws inside a laboratory record, a model or a joint table, or in weighted form, are listed only for the physics results on the map. ' +
      'Experimental conditions link to their Lean source. Those results appear only in the full catalogue. ' +
      'Select a theorem or file name to open its declaration on GitHub.',
    render(el, { model }) {
      if (!controls.has(el)) {
        const audit = readAudit(model);
        if (!audit) {
          el.append(K.el('p', { class: 'error', text: 'The audit and catalogue must cover the same theorems.' }));
          return;
        }
        controls.set(el, directory(audit, model));
      }
      el.append(controls.get(el));
    }
  });
})();
