const { createHash } = require('node:crypto');
const fs = require('node:fs'), path = require('node:path');
const labels = require('./questions');
const targets = new Map();
fs.readFileSync(path.join(__dirname, '../../lean/UnsolvedTargets.lean'), 'utf8').split(/\r?\n/).forEach((line, i) => {
  const match = /^def (\w+)\b/.exec(line);
  if (match) targets.set(match[1], i + 1);
});

// A MapID can have several questions. Match on content so moving a question
// within TODO never swaps its link with another one under the same result.
function questionLabel({ parent, text, line }) {
  const matches = labels.filter(([box, phrase]) =>
    parent === box && text.toLowerCase().includes(phrase.toLowerCase()));
  if (matches.length > 1) throw Error('Ambiguous research labels at TODO line ' + line);
  if (matches.length) {
    const [, , id, title, target] = matches[0];
    if (!targets.has(target)) throw Error('Missing UnsolvedTargets.' + target + ' for ' + id);
    return { id, title, target, targetLine: targets.get(target) };
  }
  // A plain TODO entry works on its own, even without a custom title.
  const key = createHash('sha256').update(text).digest('hex').slice(0, 10);
  return { id: parent + '-' + key, title: text.split(/(?<=[.?!])\s/, 1)[0] };
}

/* A MapID can have tasks in all three sections. Priority belongs to the task
   and does not change the dependencies or proof status of the map box. */
const sections = ['Critical Path', 'Other Solved', 'Unsolved'];
const headings = sections.map(s => s.toUpperCase());
// Question links share the same hash as the map, its views and older bookmarks.
const reserved = new Set(['map', 'overview', 'list', 'research', 'proofs', 'theorems', 'given-labs']);
function readTasks(text, nodes) {
  const known = new Set(nodes.map(n => n.id)), ids = new Set();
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
      Object.assign(task, questionLabel(task));
      if (ids.has(task.id) || known.has(task.id) || reserved.has(task.id))
        throw Error('Duplicate research ID ' + task.id);
      ids.add(task.id);
    }
    tasks.push(task);
  }
  if (next !== headings.length) throw Error('Missing TODO section ' + headings[next]);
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
  const left = new Set(nodes.filter(n => !['ax', 'setting'].includes(n.k)).map(n => n.id));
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
