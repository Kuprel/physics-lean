/* A TODO entry belongs to one subject and points to one MapID. Neither adds a proof dependency. */
(function () {
  'use strict';
  const K = window.StatusKit;
  const queues = window.MAP_STATUS?.queues;
  if (!queues) return;
  const size = groups => groups.reduce((sum, g) => sum + g.count, 0);
  const boxes = new Set(queues.proofs.flatMap(g => Object.keys(g.parents)));
  StatusPage.add({
    id: 'tasks', order: 20, short: 'TODO by subject',
    title: size(queues.proofs) + ' proof tasks across ' + boxes.size + ' map boxes',
    lede: 'Select a subject to read its TODO entries. A task may extend a result already checked in Lean. ' +
      '<a href="../?color=tasks#map">Show task counts on the graph</a>.',
    render(el, ctx) {
      const columns = K.el('div', { class: 'task-subjects' });
      el.append(columns);
      for (const [view, title] of [['proofs', 'Proof tasks'], ['research', 'Research questions']]) {
        const groups = queues[view];
        const section = K.el('section', { class: view });
        section.append(K.el('h3', {}, [K.el('a', { href: '../#' + view, text: title + ' (' + size(groups) + ')' })]));
        const largest = Math.max(...groups.map(g => g.count));
        groups.forEach(({ group, count, parents }, index) => {
          const link = K.el('a', { class: 'subject-name', href: '../#' + view + '/group-' + (index + 1) },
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
              K.el('b', { text: parents[id] })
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
