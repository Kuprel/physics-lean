// Run with node --test map/tools/ids.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const { canonical, searchId, searchLink, resolve, former } = require('../ids');
const read = file => fs.readFileSync(path.join(__dirname, '..', '..', file), 'utf8');
const ctx = vm.createContext({ window: {} });
for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'formal', 'status-data', 'catalogue-data'])
  vm.runInContext(read('map/' + file + '.js'), ctx);
const { MAP_NODES: nodes, MAP_TOPICS: topics, MAP_LINKS: links, MAP_STATUS: status, MAP_TASKS: tasks } = ctx.window;
const byId = Object.fromEntries(nodes.map(n => [n.id, n]));
function current(id) {
  assert.ok(Object.hasOwn(byId, id), 'Unknown or obsolete MapID ' + id);
  assert.equal(canonical(id), id);
}

test('every former MapID resolves without adding duplicate nodes or losing filters', () => {
  assert.equal(Object.keys(byId).length, nodes.length);
  for (const n of nodes) {
    current(n.id);
    assert.equal(n.id.startsWith('given-'), n.k === 'as', n.id);
    for (const id of [...(n.related || []), ...Object.keys(n.via || {})]) current(id);
  }
  for (const [old, id] of Object.entries(former)) {
    current(id);
    assert.equal(searchId(old), id);
    for (const prefix of ['', 'research/', 'proofs/', 'theorems/'])
      assert.equal(resolve(prefix + old, byId, topics), prefix + id);
    if (byId[id].k === 'op') assert.equal(resolve('rq-' + old, byId, topics), id);
  }
  for (const id of ['map', 'proofs/critical', 'research/group-1', 'unsolved'])
    assert.equal(resolve(id, byId, topics), id);
});

test('Status, TODO, dependency links and article bookmarks use current IDs', () => {
  for (const t of tasks) current(t.parent);
  for (const id of Object.keys(status.firstChecked)) current(id);
  for (const [id, axioms] of Object.entries(status.leanAxioms)) {
    current(id);
    axioms.forEach(current);
  }
  for (const mod of status.modules) mod.boxes.forEach(current);
  for (const key of Object.keys(links)) {
    key.split('>').forEach(current);
    assert.equal(searchLink(key), key);
  }
  for (const file of ['info/index.html', 'info/spheres.html', 'tools/checked.html']) {
    for (const [, id] of read(file).matchAll(/href="\.\.\/#([\w-]+)"/g))
      if (!['map', 'research', 'proofs', 'theorems', 'unsolved', 'overview', 'list'].includes(id)) current(id);
  }
});

test('Status includes the exact MapID or link ID in hover text and keeps the subject list', () => {
  const env = vm.createContext({ window: { MAP_STATUS: status },
    document: { createElement: () => ({ getContext: () => null }) } });
  vm.runInContext(read('status/kit.js'), env);
  const { StatusKit: kit, StatusPage: page } = env.window;
  for (const node of nodes) assert.ok(kit.mapTitle(node.t, node.id).includes('<code>' + node.id + '</code>'));
  for (const [key, e] of Object.entries(links)) {
    if (e.kind !== 'cited') continue;
    assert.ok(kit.mapTitle('Link', ...key.split('>')).includes(key.replace('>', '&gt;')));
  }
  env.StatusPage = page;
  vm.runInContext(read('status/viz-tasks.js'), env);
  assert.deepEqual(Array.from(page.sections, s => s.id), ['tasks']);
});
