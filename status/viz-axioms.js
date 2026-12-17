/* Each row starts at a proof on the map. A map ancestor alone never
   earns a filled dot. Each column is one of the 26 physical premises. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const step = n => +(n.s?.match(/\d+/)?.[0] || 99);
  const list = labels => labels.join(', ') || 'None';
  const charts = new WeakMap();
  const kinds = { '': 'All results', standard: 'Lean only', strict: 'Lean + A1–A26', pr: 'Other proofs' };

  function matrix(el, { model: m, redraw }) {
    const columns = m.axioms.map(n => ({ id: n.id, title: n.t, label: n.id.split('-')[0].toUpperCase() }))
      .sort((a, b) => +a.label.slice(1) - +b.label.slice(1));
    const rows = [], groups = [];
    const table = K.el('table', { class: 'axiom-matrix', 'aria-label': 'Numbered axioms by proved map result' });
    const head = K.el('tr', {}, [K.el('th', { scope: 'col' }, ['Map result',
      K.el('span', { text: 'Results using each axiom' })])]);
    for (const col of columns) {
      col.count = K.el('span');
      col.link = K.el('a', { href: K.mapLink(col.id) }, [col.label, col.count]);
      K.hover(col.link, () => K.mapTitle(col.title, col.id) +
        '<div class="k">' + K.plural(+col.count.textContent, 'visible result', 'visible results') + '</div>');
      col.th = K.el('th', { scope: 'col' }, [col.link]);
      head.append(col.th);
    }
    table.append(K.el('thead', {}, [head]));
    for (const part of m.PARTS) {
      const members = m.results.filter(n => m.info[n.id].part === part.key).sort((a, b) => step(a) - step(b));
      if (!members.length) continue;
      const body = K.el('tbody', {}, [K.el('tr', { class: 'matrix-group' }, [
        K.el('th', { scope: 'rowgroup', colspan: columns.length + 1 }, [K.el('span', { text: part.label })])
      ])]);
      const group = { body, members: [] };
      for (const n of members) {
        const info = m.info[n.id], lean = [], map = [];
        const kind = info.proofStatus;
        const label = K.el('a', { href: K.mapLink(n.id), text: n.t, 'aria-label': n.t + ', ' + kinds[kind] });
        const tr = K.el('tr', { 'data-proof': kind }, [K.el('th', { scope: 'row' }, [label])]);
        for (const col of columns) {
          const inProof = info.leanAxioms.includes(col.id);
          const td = K.el('td');
          if (inProof || info.ancestors.has(col.id)) {
            (inProof ? lean : map).push(col.label);
            td.className = inProof ? 'lean' : 'map';
            const text = inProof ? 'In proof' : 'Map only';
            td.append(K.el('span', { class: 'matrix-mark', 'aria-label': text, role: 'img' }));
            const detail = inProof ? (info.axiomPaths[col.id]?.join(' → ') || 'Lean matches this premise.') :
              'The map shows a connection. The indexed proof has no matching premise.';
            K.hover(td, () => K.mapTitle(col.title, col.id) + K.mapTitle(n.t, n.id) +
              '<div class="k">' + K.esc(detail) + '</div>',
              () => col.th.classList.add('active'), () => col.th.classList.remove('active'));
          }
          tr.append(td);
        }
        const row = { id: n.id, title: n.t, part: part.label, kind, status: kinds[kind],
          lean: list(lean), map: list(map), search: (n.t + ' ' + n.id).toLowerCase(), tr };
        rows.push(row);
        group.members.push(row);
        body.append(tr);
      }
      groups.push(group);
      table.append(body);
    }

    const grid = K.el('div', { class: 'matrix-scroll', role: 'region', tabindex: 0,
      'aria-label': 'Scroll through results and numbered axioms' }, [table]);
    grid.addEventListener('scroll', () => K.tip.hide(), { passive: true });
    const key = K.el('details', { class: 'matrix-key' }, [K.el('summary', { text: 'Names of A1–A26' })]);
    key.append(K.el('div', {}, columns.map(c => K.el('a', { href: K.mapLink(c.id), text: c.title }))));
    const input = K.el('input', { type: 'search', placeholder: 'Find a result or MapID',
      'aria-label': 'Filter results by title or MapID' });
    const tabs = K.el('div', { class: 'proof-filters', role: 'group', 'aria-label': 'Proof status' });
    const count = K.el('span', { class: 'proof-count', role: 'status' });
    const empty = K.el('p', { class: 'empty', text: 'No matching results. Clear the search or select All results.' });
    const query = new URLSearchParams(location.search);
    let selected = '';
    for (const [kind, label] of Object.entries(kinds)) {
      const total = rows.filter(r => !kind || r.kind === kind).length;
      if (total && query.get('results') === kind) selected = kind;
      const button = K.el('button', { type: 'button', class: 'btn', 'data-proof': kind,
        disabled: !total ? '' : null }, [label, K.el('b', { text: total })]);
      button.addEventListener('click', () => {
        selected = kind;
        const url = new URL(location.href);
        if (kind) url.searchParams.set('results', kind); else url.searchParams.delete('results');
        if (url.protocol !== 'file:') history.replaceState(history.state, '', url);
        redraw();
      });
      tabs.append(button);
    }
    input.addEventListener('input', redraw);
    el.before(K.el('div', { class: 'proof-tools' }, [tabs, input]), count);

    // Keep the grid and its links across keystrokes. Recompute only visible
    // rows and the 26 counts, including when viewing the compact list.
    return () => {
      K.tip.hide();
      for (const b of tabs.children) b.setAttribute('aria-pressed', String(b.dataset.proof === selected));
      const q = input.value.trim().toLowerCase();
      const visible = rows.filter(r => {
        r.tr.hidden = (!!selected && selected !== r.kind) || !r.search.includes(q);
        return !r.tr.hidden;
      });
      for (const g of groups) g.body.hidden = !g.members.some(r => !r.tr.hidden);
      for (const col of columns) {
        const n = visible.filter(r => m.info[r.id].leanAxioms.includes(col.id)).length;
        col.count.textContent = n;
        col.link.setAttribute('aria-label', col.title + ', ' + K.plural(n, 'result', 'results'));
      }
      count.textContent = visible.length + ' of ' + rows.length + ' results';
      el.append(visible.length ? grid : empty, key);
      return {
        columns: [
          { key: 'title', label: 'Result', link: r => K.mapLink(r.id) },
          { key: 'part', label: 'Part' },
          { key: 'status', label: 'Proof status' },
          { key: 'lean', label: 'Reached in Lean' },
          { key: 'map', label: 'Only on the map' }
        ],
        rows: visible
      };
    };
  }

  StatusPage.add({
    id: 'axioms', order: 5, short: 'A1–A26 by result', tableLabel: 'Compact list',
    title: 'Which numbered axioms does each proof use?',
    lede: 'A filled dot marks a premise reached in the Lean proof. A ring marks a connection found only on the map. ' +
      'Select a result or a column heading to open it on the map.',
    how: 'Each row follows the main theorem when the map names one. Otherwise it follows all the listed theorems. ' +
      'The index traces proof terms to named hypotheses, including the reviewed groups of hypotheses. ' +
      'A blank row alone does not establish that a proof is free of physical assumptions.',
    render(el, ctx) {
      if (!ctx.model.results.length || !ctx.model.axioms.length) {
        el.append(K.el('p', { class: 'empty', text: 'No results or axioms are on the map yet.' }));
        return;
      }
      if (!charts.has(el)) charts.set(el, matrix(el, ctx));
      return charts.get(el)();
    }
  });
})();
