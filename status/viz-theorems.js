/* Named declarations from the Lean catalogue. Logical axiom sets come
   from collectAxioms. The A1–A26 filters use proof paths, never proximity
   to a map box or absence of a #print axioms entry. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const fmt = n => n.toLocaleString('en-US');
  const pageSize = 25;
  const github = 'https://github.com/kuprel/physics-lean/blob/main/lean/FromAxioms/';
  const controls = new WeakMap();

  function readAudit(model) {
    const audit = window.MAP_THEOREM_AUDIT;
    const catalogue = window.MAP_THEOREMS;
    if (!audit || !catalogue?.length || !audit.numbered || !Array.isArray(audit.standard) ||
        audit.standard.join() !== window.MapModel.STANDARD.join() ||
        audit.logical?.length !== catalogue.length || !(audit.snapshot && /^[a-f0-9]{40}$/.test(audit.snapshot)
          ? /^[0-7?]+$/ : /^[0-7]+$/).test(audit.logical)) return null;
    const reviewed = new Map();
    for (const n of model.results) if (model.info[n.id].proofStatus === 'standard') {
      for (const ref of n.lean) {
        if (!reviewed.has(ref)) reviewed.set(ref, []);
        reviewed.get(ref).push(n);
      }
    }
    const rows = catalogue.map(([ref, line], i) => {
      const [module, local] = ref.split(':');
      const name = local.startsWith('FromAxioms.') ? local : 'FromAxioms.' + module + '.' + local;
      const { direct = [], via = [], noProjectInputs = false } = audit.numbered[ref] || {};
      return { ref, name, module, line, direct, via, noProjectInputs, pure: reviewed.get(ref),
        mask: audit.logical[i] === '?' ? '?' : +audit.logical[i],
        search: (ref + ' ' + name).toLowerCase(), url: github + encodeURIComponent(module) + '.lean#L' + line };
    });
    return { rows, standard: audit.standard };
  }

  function exportRows(rows, names) {
    const csv = [['Theorem', 'Module', 'Line', 'Logical axioms', 'Direct premises', 'Indirect premises',
      'Indirect only with no project names in inputs', 'Reviewed pure results', 'Source']];
    for (const r of rows) csv.push([r.name, r.module, r.line, names(r.mask).join(' '),
      r.direct.join(' '), r.via.join(' '), r.noProjectInputs ? 'Yes' : '', (r.pure || []).map(n => n.id).join(' '), r.url]);
    const text = csv.map(row => row.map(v => '"' + String(v).replaceAll('"', '""') + '"').join(',')).join('\r\n');
    const href = URL.createObjectURL(new Blob([text], { type: 'text/csv;charset=utf-8' }));
    const a = K.el('a', { href, download: 'lean-theorem-axioms.csv' });
    a.click();
    setTimeout(() => URL.revokeObjectURL(href), 1000);
  }

  function directory({ rows, standard }, model) {
    const params = new URLSearchParams(location.search);
    const names = mask => mask === '?' ? ['Pending'] : standard.filter((_, i) => mask & (1 << i));
    const axes = new Map(model.axioms.map(n => [n.id.split('-')[0].toUpperCase(), n]));
    const direct = rows.filter(r => r.direct.length).length;
    const via = rows.filter(r => !r.direct.length && r.via.length).length;
    const filters = [
      ['reviewed', 'Reviewed pure proofs', rows.filter(r => r.pure).length],
      ['none', 'No A1–A26 path', rows.length - direct - via],
      ['any', 'Any A1–A26 path', direct + via],
      ['direct', 'Direct premises', direct],
      ['via', 'Indirect paths only', via],
      ['via-library', 'Indirect, no project inputs', rows.filter(r => r.noProjectInputs).length],
      ['all', 'All theorems', rows.length]
    ];
    const root = K.el('div', { class: 'theorem-directory' });
    const search = K.el('input', { type: 'search', value: params.get('theorem') || '',
      placeholder: 'Find a theorem or module', 'aria-label': 'Search theorems and modules', spellcheck: 'false' });
    const route = K.el('select', { 'aria-label': 'Numbered premises' });
    for (const [value, label, count] of filters) route.add(new Option(label + ' (' + fmt(count) + ')', value));
    const single = K.el('optgroup', { label: 'Individual premises' });
    for (const [label, n] of axes) {
      const count = rows.filter(r => r.direct.includes(label) || r.via.includes(label)).length;
      single.append(new Option(n.t + ' (' + fmt(count) + ')', label));
    }
    route.append(single);
    const logic = K.el('select', { 'aria-label': 'Exact set of logical axioms' });
    logic.add(new Option(rows.some(r => r.mask === '?') ? 'All audit states' : 'Any standard subset', ''));
    const masks = new Map();
    for (const r of rows) masks.set(r.mask, (masks.get(r.mask) || 0) + 1);
    for (const mask of [...masks.keys()].sort((a, b) => (b === '?' ? -1 : b) - (a === '?' ? -1 : a))) {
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
      K.el('thead', {}, [K.el('tr', {}, ['Theorem or lemma', 'Source', 'Logical axioms', 'Numbered premises']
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
        const sources = K.el('td', { 'data-label': 'Numbered premises' });
        for (const [group, labels] of [['Direct', r.direct], ['Via proof', r.via]]) {
          if (!labels.length) continue;
          const line = K.el('div', { class: 'theorem-inputs' }, [group]);
          for (const label of labels) line.append(K.el('a', { href: K.mapLink(axes.get(label).id), text: label }));
          sources.append(line);
        }
        if (r.noProjectInputs) sources.append(K.el('small', { text: 'No indexed project names in input types' }));
        if (r.pure) for (const n of r.pure) sources.append(K.el('a', {
          class: 'pure-proof', href: K.mapLink(n.id), text: 'Lean only · ' + n.n, title: n.mathReview.note
        }));
        if (!sources.childElementCount) sources.textContent = 'No indexed path';
        body.append(K.el('tr', {}, [
          K.el('th', { scope: 'row' }, [K.el('a', { href: r.url, title: r.name, target: '_blank',
            rel: 'noopener noreferrer', text: r.name.slice('FromAxioms.'.length) + ' ↗' })]),
          K.el('td', { 'data-label': 'Source', text: r.module + '.lean · ' + r.line }),
          K.el('td', { 'data-label': 'Logical axioms', text: names(r.mask).join(', ') || 'None' }), sources
        ]));
      }
    }
    function filter(start = 1) {
      const term = search.value.toLowerCase().trim();
      const words = term.split(/\s+/);
      const category = route.value;
      matches = rows.filter(r => {
        if (logic.value && String(r.mask) !== logic.value) return false;
        if (!words.every(word => r.search.includes(word))) return false;
        if (category === 'reviewed') return !!r.pure;
        if (category === 'none') return !r.direct.length && !r.via.length;
        if (category === 'any') return r.direct.length || r.via.length;
        if (category === 'direct') return r.direct.length;
        if (category === 'via') return !r.direct.length && r.via.length;
        if (category === 'via-library') return r.noProjectInputs;
        return category === 'all' || r.direct.includes(category) || r.via.includes(category);
      });
      // A map link names a specific proof. Show it before longer names
      // that happen to start with the same text.
      const exact = term && matches.findIndex(r => r.ref.toLowerCase() === term || r.name.toLowerCase() === term);
      if (exact > 0) matches.unshift(...matches.splice(exact, 1));
      show(start);
    }
    search.oninput = route.onchange = logic.onchange = () => filter();
    reset.onclick = () => { search.value = logic.value = ''; route.value = 'reviewed'; filter(); search.focus(); };
    widen.onclick = () => { route.value = 'all'; logic.value = ''; filter(); search.focus(); };
    prev.onclick = () => show(page - 1);
    next.onclick = () => show(page + 1);
    pageNumber.onchange = () => show(pageNumber.valueAsNumber);
    download.onclick = () => exportRows(matches, names);
    filter(+params.get('page'));
    return root;
  }

  StatusPage.add({
    id: 'theorems', order: 7, short: 'Theorem audit',
    title: 'Theorems using only standard Lean axioms',
    lede() {
      const audit = window.MAP_THEOREM_AUDIT;
      if (!audit) return 'The per-theorem Lean audit is unavailable.';
      const count = audit.logical.length, withPremise = Object.keys(audit.numbered).length;
      if (audit.snapshot && /^[a-f0-9]{40}$/.test(audit.snapshot)) {
        const checked = count - audit.logical.split('?').length + 1;
        return 'The list opens with reviewed proofs on green map nodes. The <a href="https://github.com/Kuprel/physics-lean/tree/' +
          audit.snapshot + '">saved proof index</a> traces ' + fmt(withPremise) + ' of ' + fmt(count) +
          ' theorems and lemmas to A1–A26. Exact logical axiom sets are available for ' + fmt(checked) +
          ' proofs. Pending rows still show their indexed dependencies. A proof with no numbered path can still assume a physical model.';
      }
      return 'Lean checked <strong>' + fmt(count) + '</strong> named theorems and lemmas using at most ' +
        '<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. ' +
        'A1–A26 appear as hypotheses in ' + fmt(withPremise) + ' of these statements or in proofs they use. ' +
        'The list opens with the proofs on green map nodes, reviewed for physical and model assumptions. ' +
        'The broader <strong>No A1–A26 path</strong> filter covers ' + fmt(count - withPremise) +
        ' theorems and can include conditional results.';
    },
    how: 'A direct match appears in the theorem’s inputs. An indirect path goes through another proof. ' +
      '“Indirect, no project inputs” finds cases where the input types mention no indexed project declarations. ' +
      'For example, a proof can construct its own witness for a numbered premise. ' +
      'An equation can still encode a physical assumption. Select a theorem to inspect its Lean source.',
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
