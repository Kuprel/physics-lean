/* A TODO entry belongs to one subject and points to one MapID. Neither adds a proof dependency. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const queues = window.MAP_STATUS?.queues;
  if (!queues) return;
  const size = groups => groups.reduce((sum, g) => sum + g.count, 0);
  const proofs = [...queues.critical, ...queues.other];
  const boxes = new Set(proofs.flatMap(g => Object.keys(g.parents)));

  // Take the intersection from the same model as the matrix. The names and
  // counts here change when a premise is discharged or a new route is added.
  StatusPage.add({
    id: 'critical', order: 15, short: 'Critical path',
    title: 'Two ways to prove the area bound',
    lede: 'The checked theorem <a href="../#H">H</a> requires the shared inputs and either route below. ' +
      'The <a href="../#area-bound">bound from the nine axioms alone</a> is still open.',
    render(el, { model: m }) {
      const common = m.info.H.debts, ids = m.byId.H.d;
      const cols = K.el('div', { class: 'bound-paths' });
      function group(name, href, entries) {
        const list = K.el('ul', {});
        for (const d of entries) list.append(K.el('li', {}, [K.el('a', {
          href: K.mapLink(d.id || d.edge.to), text: d.label
        })]));
        cols.append(K.el('section', {}, [
          K.el('h3', {}, [K.el('a', { href, text: name + ' (' + entries.length + ')' })]),
          entries.length ? list : K.el('p', { text: 'No extra inputs.' })
        ]));
      }
      group('Shared inputs', K.mapLink('H'), common);
      for (const id of ids) group(id === 'sheet-count' ? 'Light-sheet route' : 'Capture route', K.mapLink(id),
        m.info[id].debts.filter(d => !common.includes(d)));
      el.append(cols);
    },
    how: 'Each link opens the corresponding map box. The first three groups of the ' +
      '<a href="../#proofs/critical">critical path in TODO</a> list the remaining proof tasks for these inputs.'
  });
  StatusPage.add({
    id: 'tasks', order: 20, short: 'TODO by subject',
    title: size(proofs) + ' proof tasks across ' + boxes.size + ' map boxes',
    lede: 'Select a subject to read its TODO entries. Each of the <a href="../#unsolved">' +
      size(queues.research) + ' unsolved problems</a> has a separate box. ' +
      '<a href="../?color=tasks#map">Show task counts on the graph</a>.',
    render(el, ctx) {
      const columns = K.el('div', { class: 'task-subjects' });
      el.append(columns);
      for (const [view, title] of [['critical', 'Critical Path'], ['other', 'Other Solved'], ['research', 'Unsolved']]) {
        const url = view === 'research' ? '../#research' : '../#proofs/' + view;
        const groups = queues[view];
        const section = K.el('section', { class: view === 'research' ? view : 'proofs' });
        section.append(K.el('h3', {}, [K.el('a', { href: url, text: title + ' (' + size(groups) + ')' })]));
        const largest = Math.max(...groups.map(g => g.count));
        groups.forEach(({ group, count, parents }, index) => {
          const link = K.el('a', { class: 'subject-name', href: url + (view === 'research' ? '/group-' : '-') + (index + 1) },
            [K.el('span', { text: group }), K.el('b', { text: count })]);
          link.style.setProperty('--fraction', (100 * count / largest) + '%');
          const ids = Object.keys(parents).sort((a, b) => parents[b] - parents[a]);
          const details = K.el('details', {}, [K.el('summary', {
            text: K.plural(ids.length, 'map box', 'map boxes'), 'aria-label': 'Map boxes for ' + group
          })]);
          const list = K.el('ul', {});
          for (const id of ids) {
            list.append(K.el('li', {}, [
              K.el('a', { href: K.mapLink(id), text: ctx.model.byId[id].t }),
              view === 'research' ? null : K.el('b', { text: parents[id] })
            ]));
          }
          details.append(list);
          section.append(K.el('div', { class: 'subject' }, [link, details]));
        });
        columns.append(section);
      }
    }
  });
})();
