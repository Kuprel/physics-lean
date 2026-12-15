const fs = require('node:fs'), path = require('node:path');
const targets = new Map();
fs.readFileSync(path.join(__dirname, '../../lean/UnsolvedTargets.lean'), 'utf8').split(/\r?\n/).forEach((line, i) => {
  const match = /^def (\w+)\b/.exec(line);
  if (match) targets.set(match[1], i + 1);
});

// Each unsolved entry names its own map node. Proof tasks can share a result.
const sections = ['Critical Path', 'Other Solved', 'Unsolved'];
const headings = sections.map(s => s.toUpperCase());
// Question links share the same hash as the map, its views and older bookmarks.
const reserved = new Set(['map', 'overview', 'list', 'research', 'unsolved', 'proofs', 'theorems', 'given-labs']);
function readTasks(text, nodes) {
  const known = new Map(nodes.map(n => [n.id, n])), ids = new Set(), used = new Set();
  const lines = text.split(/\r?\n/), tasks = [];
  let group, section, next = 0;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (!line || line === 'Only after all the established results above are proved.') continue;
    if (headings.includes(line)) {
      if (line !== headings[next]) throw Error('Unexpected TODO section at line ' + (i + 1) + ': ' + line);
      section = sections[next++];
      group = null;
      if (lines[i + 1] === '='.repeat(line.length)) i++;
      continue;
    }
    if (!section) throw Error('TODO must start with ' + headings[0]);
    if (/^[A-Z][A-Z, -]+$/.test(line) && !known.has(line) && !/^  /.test(lines[i + 1])) {
      group = (line[0] + line.slice(1).toLowerCase()).replace('Anti-de sitter', 'Anti-de Sitter');
      continue;
    }
    if (!known.has(line) || !group) throw Error('TODO line ' + (i + 1) + ' needs a known MapID and a group');
    const task = { parent: line, section, group, line: i + 1 };
    const body = [];
    while (/^  /.test(lines[i + 1])) body.push(lines[++i].trim());
    task.text = body.join(' ');
    if (!task.text) throw Error('Empty task at TODO line ' + task.line);
    if (section === 'Unsolved') {
      const { k, id, t: title, target } = known.get(line);
      if (k !== 'op' || !title || reserved.has(id)) throw Error('Expected an open problem at TODO line ' + task.line);
      if (ids.has(id)) throw Error('Duplicate research ID ' + id);
      if (!targets.has(target) || used.has(target)) throw Error('Missing or repeated Lean target for ' + id);
      Object.assign(task, { id, title, target, targetLine: targets.get(target) });
      ids.add(id);
      used.add(target);
    } else if (known.get(line).k === 'op') {
      throw Error('Proof task needs a result or input at TODO line ' + task.line);
    }
    tasks.push(task);
  }
  if (next !== headings.length) throw Error('Missing TODO section ' + headings[next]);
  for (const n of nodes) if (n.k === 'op' && !ids.has(n.id)) throw Error('Open problem missing from TODO: ' + n.id);
  return tasks;
}

// Multi-source breadth-first search. Keep every box tied for shortest
// distance, including boxes that name the same declaration directly.
function theoremIndex(nodes, decls) {
  const reached = new Map(), queue = [];
  function visit(name, steps, ids) {
    if (!reached.has(name)) {
      reached.set(name, { steps, boxes: new Set() });
      queue.push(name);
    }
    const entry = reached.get(name);
    if (entry.steps === steps) for (const id of ids) entry.boxes.add(id);
  }
  for (const n of nodes) for (const ref of n.lean || []) visit(ref, 0, [n.id]);
  for (const name of queue) {
    const { steps, boxes } = reached.get(name), d = decls[name];
    for (const dep of [...d.uses, ...d.stmt]) visit(dep, steps + 1, boxes);
  }
  const rows = [];
  for (const [ref, d] of Object.entries(decls)) {
    if (d.kind !== 'theorem' && d.kind !== 'lemma') continue;
    const hit = reached.get(ref);
    rows.push([ref, d.line, hit ? hit.steps : -1, hit ? [...hit.boxes] : []]);
  }
  return rows;
}

function checkBranches(branches, nodes) {
  const left = new Set(nodes.filter(n => !['ax', 'setting', 'op'].includes(n.k)).map(n => n.id));
  for (const b of branches) {
    for (const id of [...Object.keys(b.landmarks), ...b.more]) {
      if (!left.delete(id)) throw Error('Unknown or repeated branch member ' + id);
    }
  }
  if (left.size) throw Error('Missing from the overview branches: ' + [...left].join(', '));
}

// Count tasks by subject and MapID. Keep TODO order for the group links on the status page.
function taskGroups(tasks) {
  const groups = new Map();
  for (const { group, parent } of tasks) {
    if (!groups.has(group)) groups.set(group, { group, count: 0, parents: {} });
    const row = groups.get(group);
    row.count++;
    row.parents[parent] = (row.parents[parent] || 0) + 1;
  }
  return [...groups.values()];
}

module.exports = { readTasks, theoremIndex, checkBranches, taskGroups };
