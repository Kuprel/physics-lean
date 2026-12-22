const fs = require('node:fs'), path = require('node:path');
const { proofTargets } = require('../ids');
const targets = new Map();
for (const layer of ['math', 'physics']) readTargets('lean/' + layer + '/UnsolvedTargets.lean');

function readTargets(targetFile) {
  const lines = fs.readFileSync(path.join(__dirname, '../..', targetFile), 'utf8').split(/\r?\n/);
  const namespaces = [];
  lines.forEach((line, i) => {
    if (line.startsWith('namespace ')) namespaces.push(line.slice(10));
    if (line === 'end ' + namespaces.at(-1)) namespaces.pop();
    const match = /^def (\w+)\b/.exec(line);
    if (match && namespaces.length === 1 && namespaces[0] === 'UnsolvedTargets') {
      if (targets.has(match[1])) throw Error('Repeated Lean target ' + match[1]);
      targets.set(match[1], { targetFile, targetLine: i + 1 });
    }
  });
}

// Keep the catalogue section keys used by previous snapshots. Normalize
// headings only, leaving task bodies, line numbers and sorting output intact.
const headingAliases = new Map([
  ['MATH SOLVED', 'SOLVED PURE'], ['MATH UNSOLVED', 'UNSOLVED PURE'],
  ['PHYSICS SOLVED', 'SOLVED'], ['PHYSICS UNSOLVED', 'UNSOLVED'],
  ['SOLVED PHYSICS', 'SOLVED'], ['UNSOLVED PHYSICS', 'UNSOLVED'],
  ['OTHER SOLVED', 'SOLVED']
]);
const headingKey = line => headingAliases.get(line) ?? line;
const numberedQuestion = /^(U[1-9]\d*): ([a-z][a-z0-9-]*)$/;

function proofText(body) {
  const task = {};
  task.text = body.join(' ');
  if (body[0]?.startsWith('- ')) {
    task.statements = [];
    for (const line of body) {
      if (line.startsWith('- ')) task.statements.push(line.slice(2));
      else task.statements[task.statements.length - 1] += ' ' + line;
    }
    task.text = task.statements.join(' ');
    return task;
  }
  // Retain the numbered proof obligations under a single map ID.
  // Wrapped prose stays in the same paragraph.
  if (body.some(line => /^1\. /.test(line))) {
    const parts = [], intro = [];
    for (const line of body) {
      const heading = line.match(/^(\d+)\. (.+)$/);
      if (heading && Number(heading[1]) === parts.length + 1) {
        parts.push({ title: heading[2], lines: [] });
      } else {
        (parts.length ? parts.at(-1).lines : intro).push(line);
      }
    }
    task.intro = intro.join(' ');
    task.parts = parts.map(({title, lines}) => ({title, text: lines.join(' ')}));
  }
  return task;
}

// Each unsolved entry names its own map node. Proof tasks can share a result.
const sections = ['Critical Path', 'Assumptions', 'Solved Pure', 'Unsolved Pure', 'Solved', 'Unsolved'];
// Question links share the same hash as the map, its views and older bookmarks.
const reserved = new Set(['map', 'overview', 'list', 'research', 'unsolved', 'unsolved-pure', 'proofs', 'theorems']);
function readTasks(text, nodes) {
  const known = new Map(nodes.map(n => [n.id, n])), ids = new Set(), used = new Set();
  const open = nodes.filter(n => n.k === 'op' && n.code).sort((a, b) => +a.code.slice(1) - +b.code.slice(1));
  const lines = text.split(/\r?\n/), tasks = [], proofIds = new Set();
  // Earlier versions had one section for each kind of task.
  const keys = lines.map(headingKey);
  const present = sections.filter(s => !s.endsWith(' Pure') || keys.includes(s.toUpperCase()));
  // Older snapshots grouped math and physics separately or put both
  // solved sections first. Keep strict ordering within each format.
  const mathOpen = keys.indexOf('UNSOLVED PURE'), physicsSolved = keys.indexOf('SOLVED');
  if (physicsSolved >= 0 && physicsSolved < mathOpen) {
    present.splice(present.indexOf('Solved'), 1);
    present.splice(present.indexOf('Unsolved Pure'), 0, 'Solved');
  }
  const headings = present.map(s => s.toUpperCase());
  const first = keys.find(Boolean);
  // Once the proof queue is empty the file starts at the unsolved questions.
  let section, next = first === 'UNSOLVED' ? headings.indexOf(first) :
    first === 'SOLVED' || first === 'SOLVED PURE' ? 2 : first === 'ASSUMPTIONS' ? 1 : 0;
  for (let i = 0; i < lines.length; i++) {
    let line = lines[i];
    if (!line) continue;
    const heading = keys[i];
    if (headings.includes(heading)) {
      if (heading !== headings[next]) throw Error('Unexpected TODO section at line ' + (i + 1) + ': ' + line);
      section = present[next++];
      if (lines[i + 1] === '='.repeat(line.length)) i++;
      continue;
    }
    if (!section) throw Error('TODO must start with ' + headings[0]);
    const numbered = numberedQuestion.exec(line);
    if (numbered) {
      const [, code, id] = numbered;
      if (known.get(id)?.code !== code || open[ids.size]?.id !== id)
        throw Error('Incorrect unsolved code at TODO line ' + (i + 1) + ': ' + line);
      line = id;
    }
    const proof = Object.hasOwn(proofTargets, line) ? proofTargets[line] : null;
    const parent = proof?.parent || line;
    if (!known.has(parent)) throw Error('TODO line ' + (i + 1) + ' needs a known MapID');
    if ((known.get(parent).k === 'as') !== (section === 'Assumptions'))
      throw Error('Assumption in the wrong section or unexpected input at TODO line ' + (i + 1));
    const task = { parent, section, line: i + 1 };
    const question = section === 'Unsolved' || section === 'Unsolved Pure';
    if (!question) {
      if (proofIds.has(line)) throw Error('Group repeated TODO ID ' + line + ' under its first heading');
      proofIds.add(line);
    }
    if (proof) {
      const { target } = proof;
      if (question || used.has(target) || !targets.has(target))
        throw Error('Invalid or repeated proof target at TODO line ' + task.line);
      Object.assign(task, { proofId: line, target }, targets.get(target));
      used.add(target);
    }
    const body = [];
    while (/^  /.test(lines[i + 1])) body.push(lines[++i].trim());
    // A shared ID stays on the critical path. Its additional tasks have no research destinations.
    const extra = body.indexOf('Other Solved');
    if (extra !== -1) {
      const rest = body.splice(extra).slice(1);
      if (section !== 'Critical Path' || !body.at(-1)?.startsWith('→') ||
          !rest.length || rest.some(l => l === 'Other Solved' || l.startsWith('→')))
        throw Error('Invalid Other Solved subsection at TODO line ' + task.line);
      task.other = proofText(rest);
    }
    if (body.at(-1)?.startsWith('→')) {
      const goals = body.pop().slice(1).split(',').map(s => s.trim());
      if (section !== 'Critical Path' || new Set(goals).size !== goals.length ||
          goals.some(id => known.get(id)?.k !== 'op'))
        throw Error('Invalid research destination at TODO line ' + i);
      task.goals = goals;
    }
    if (question) task.text = body.join(' ');
    else Object.assign(task, proofText(body));
    if (!task.text) throw Error('Empty task at TODO line ' + task.line);
    if (question) {
      const { k, id, t: title, target } = known.get(line);
      if (k !== 'op' || !title || reserved.has(id)) throw Error('Expected an open problem at TODO line ' + task.line);
      if (ids.has(id)) throw Error('Duplicate research ID ' + id);
      if (!targets.has(target) || used.has(target)) throw Error('Missing or repeated Lean target for ' + id);
      Object.assign(task, { id, title, target }, targets.get(target));
      ids.add(id);
      used.add(target);
    } else if (known.get(parent).k === 'op') {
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
  const left = new Set(nodes.filter(n => !['ax', 'logic', 'constant', 'op'].includes(n.k)).map(n => n.id));
  for (const b of branches) {
    for (const id of [...Object.keys(b.landmarks), ...b.more]) {
      if (!left.delete(id)) throw Error('Unknown or repeated branch member ' + id);
    }
  }
  if (left.size) throw Error('Missing from the overview branches: ' + [...left].join(', '));
}

function todoCounts(text, nodes) {
  if (text == null) return { open: null, done: null, proofs: null, unsolved: null };
  const lines = text.split(/\r?\n/).map(line => headingKey(line).replace(numberedQuestion, '$2'));
  // Each task starts with a map ID on its own line. Older revisions used
  // inline IDs, plain-text labels or Markdown checkboxes.
  const labels = /^(?:OPEN  |DONE  |- \[[ x]\])/m.test(text);
  const ids = new Set((nodes || []).map(n => n.id));
  // A TODO revision can introduce IDs before the corresponding map commit.
  // Count its indented entries independently. readTasks checks all live IDs.
  const solved = lines.findIndex(l => l === 'SOLVED' || l === 'SOLVED PURE');
  const first = lines.find(Boolean);
  const startsSolved = ['SOLVED', 'SOLVED PURE'].includes(first);
  const onlyQuestions = first === 'UNSOLVED' && !labels && solved < 0;
  const structured = onlyQuestions || startsSolved ||
    (solved >= 0 && (lines.includes('ASSUMPTIONS') || lines.includes('CRITICAL PATH')));
  const isTask = (line, i) => structured
    ? /^[a-zA-Z][a-zA-Z0-9-]*$/.test(line) && /^  \S/.test(lines[i + 1])
    : labels
    ? line.startsWith('OPEN  ') || line.startsWith('- [ ]')
    : (ids.has(line) && /^  \S/.test(lines[i + 1])) || ids.has(/^(\S+)  \S/.exec(line)?.[1]);
  // Some older lists put more sections after the research questions. Identify
  // the original Markdown section by the introductory sentence under its heading.
  const start = lines.findIndex((l, i) => l === 'UNSOLVED' ||
    /^(?:\d+ +)?[A-Z]+ RESEARCH QUESTIONS$/.test(l) ||
    (l.startsWith('## ') && /^These (?:five are what the ledger|have no proof in the literature|are research questions)/.test(lines[i + 2])));
  const end = lines.findIndex((l, i) => i > start && /^(?:## |\d+ +[A-Z])/.test(l));
  const open = lines.filter(isTask).length;
  const done = lines.filter(l => l.startsWith('DONE  ') || l.startsWith('- [x]')).length;
  // Count each section separately. Solved entries can follow open questions.
  const splitCounts = {};
  if (lines.includes('SOLVED PURE') || lines.includes('UNSOLVED PURE')) {
    let section;
    for (const [i, line] of lines.entries()) {
      if (/^(UN)?SOLVED( PURE)?$/.test(line)) {
        section = line;
        splitCounts[section] = 0;
      } else if (section && isTask(line, i)) splitCounts[section]++;
    }
  }
  const unsolved = start < 0 ? null : 'UNSOLVED PURE' in splitCounts
    ? splitCounts['UNSOLVED PURE'] + splitCounts.UNSOLVED
    : lines.filter((l, i) => i > start && (end < 0 || i < end) && isTask(l, i)).length;
  const proofs = unsolved == null ? null : open - unsolved;
  // Older versions combined assumptions and proof tasks in Critical Path.
  const split = structured ? lines.indexOf('ASSUMPTIONS') : -1;
  const separate = split >= 0 && split < solved;
  const critical = onlyQuestions ? 0 : solved < 0 ? null : lines.slice(0, separate ? split : solved).filter(isTask).length;
  const counts = { open, done, proofs, unsolved, critical };
  if (separate) counts.assumptions = lines.filter((line, i) => i > split && i < solved && isTask(line, i)).length;
  if (startsSolved || onlyQuestions) counts.assumptions = 0;
  if ('SOLVED PURE' in splitCounts) counts.solvedPure = splitCounts['SOLVED PURE'];
  if ('UNSOLVED PURE' in splitCounts) counts.unsolvedPure = splitCounts['UNSOLVED PURE'];
  return counts;
}

// Move whole entries, preserving their text and the previous order for ties.
// Only solid cells in the dependency table count toward the rank.
function orderAssumptions(text, tasks, model) {
  const inputs = tasks.filter(t => t.section === 'Assumptions');
  if (inputs.length < 2) return text;
  const count = new Map(model.debts.filter(d => d.type === 'as').map(d => [d.id, d.blocks.length]));
  const lines = text.split('\n');
  const start = inputs[0].line - 1, end = lines.findIndex(l => /^SOLVED( PURE)?$/.test(headingKey(l.trimEnd())));
  const blocks = inputs.map(({ parent, line }, i) => ({
    size: count.get(parent) || 0,
    text: lines.slice(line - 1, inputs[i + 1] ? inputs[i + 1].line - 1 : end)
  }));
  blocks.sort((a, b) => b.size - a.size);
  return [...lines.slice(0, start), ...blocks.flatMap(b => b.text), ...lines.slice(end)].join('\n');
}

// Both lists follow the difficulty order in todo.txt. Math also respects
// transitive prerequisites. Physics tasks extend existing results, so the
// dependencies of those results need not be dependencies of the new proofs.
function orderSolved(text, tasks, model) {
  // Reordering within a section preserves the line offsets of later sections.
  for (const section of ['Solved Pure', 'Solved'])
    text = orderSection(text, tasks, model, section);
  return text;
}

function orderSection(text, tasks, model, section) {
  const solved = tasks.filter(t => t.section === section);
  if (solved.length < 2) return text;
  const lines = text.split('\n');
  const end = lines.findIndex((line, i) => i >= solved.at(-1).line && /^(UN)?SOLVED( PURE)?$/.test(headingKey(line.trimEnd())));
  if (end < 0) throw Error('Missing heading after ' + section);
  const blocks = solved.map((t, i) => ({
    task: t,
    lines: lines.slice(t.line - 1, solved[i + 1] ? solved[i + 1].line - 1 : end)
  }));
  // Keep a named follow-up after its own parent task in either section.
  const ordered = lines.slice(0, solved[0].line - 1);
  while (blocks.length) {
    const i = blocks.findIndex(({task}) => !blocks.some(({task: prev}) =>
      (section === 'Solved Pure' && model.info[task.parent].ancestors.has(prev.parent)) ||
      (task.proofId && !prev.proofId && prev.parent === task.parent)));
    if (i < 0) throw Error('Cyclic dependency in ' + section);
    ordered.push(...blocks.splice(i, 1)[0].lines);
  }
  return ordered.concat(lines.slice(end)).join('\n');
}

module.exports = { todoCounts, readTasks, theoremIndex, checkBranches, orderAssumptions, orderSolved };
