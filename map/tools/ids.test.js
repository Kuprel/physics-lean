// Run with node --test map/tools/ids.test.js
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const { canonical, searchId, searchLink, resultCode, codeRange, resolve, former, archived, theoremKey } = require('../ids');
const read = file => fs.readFileSync(path.join(__dirname, '..', '..', file), 'utf8');
const { isTarget } = require('./registry');
const targetSources = ['math', 'physics'].map(layer => read('lean/' + layer + '/UnsolvedTargets.lean')).join('\n');
const ctx = vm.createContext({ window: {} });
for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'branches', 'formal', 'status-data', 'tasks', 'catalogue-data', 'registry', 'inputs'])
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
    if (!Object.hasOwn(archived, id)) current(id);
    assert.equal(searchId(old), id);
    for (const prefix of ['', 'research/', 'proofs/', 'theorems/'])
      assert.equal(resolve(prefix + old, byId, topics), (Object.hasOwn(archived, id) ? 'theorems/' : prefix) + id);
    if (byId[id]?.k === 'op') assert.equal(resolve('rq-' + old, byId, topics), id);
  }
  for (const id of ['map', 'proofs/critical', 'research/group-1', 'unsolved'])
    assert.equal(resolve(id, byId, topics), id);
});

test('node titles and labels use theorem names or statements at every zoom level', () => {
  for (const n of nodes) {
    for (const title of [n.n, n.l, n.t]) if (title) assert.doesNotMatch(title, /\?/, n.id);
  }
  for (const branch of ctx.window.MAP_BRANCHES)
    for (const [id, title] of Object.entries(branch.landmarks)) assert.doesNotMatch(title, /\?/, id);
  for (const [id, [, title]] of Object.entries(archived)) assert.doesNotMatch(title, /\?/, id);
  for (const task of tasks) if (task.id) assert.equal(task.title, byId[task.id].t);
});

test('every map node has a sidebar formula, including axioms and open questions', () => {
  for (const n of nodes) {
    const formula = n.math || n.eq;
    assert.equal(typeof formula, 'string', n.id);
    assert.match(formula, /[=<>]|\\[a-zA-Z]+/, n.id);
    assert.doesNotMatch(formula, /[\x00-\x1f]|\\[\[(]/, n.id);
    if (n.notation) assert.equal(typeof n.notation, 'string', n.id);
    if (n.code.startsWith('U')) assert.ok(n.notation?.trim(), n.id);
  }
});

test('the same 25 physical laws appear in seven groups in Lean, the map and the essay', () => {
  const laws = Array.from(nodes.filter(n => n.k === 'ax'));
  assert.equal(laws.length, 25);
  assert.equal(codeRange(nodes, 'A'), 'A1–A25');
  const lean = read('lean/physics/Axioms.lean');
  const essay = read('info/essay.html');
  const groups = [...lean.matchAll(/^\/\-! ## (.+?) · A(\d+)–A(\d+) -\/$/gm)];
  assert.equal(groups.length, 7);
  let pos = 1;
  for (const [, name, start, end] of groups) {
    assert.equal(+start, pos);
    assert.ok(essay.includes('<h3 class="wide">' + name + '</h3>\n' +
      '  <ol class="axioms wide principles" start="' + start + '">'), name);
    for (; pos <= +end; pos++) {
      const id = 'a' + pos, code = 'A' + pos, law = laws[pos - 1];
      assert.equal(law.s, name, code);
      assert.equal(law.id, id);
      assert.equal(law.code, code);
      assert.equal(law.declaration, 'Theory.Axioms.' + code);
      assert.ok(lean.includes('\ndef ' + code + ' '), code);
      assert.equal(resolve(code, byId, topics), id);
      assert.equal(resolve(id, byId, topics), id);
      assert.ok(!Object.hasOwn(archived, id));
    }
  }
  assert.equal(pos, 26);
});

test('state separation, routing and unitary generation have the stated physical inputs', () => {
  for (const [code, id, laws] of [
    ['P31', 'deterministic-reference', ['A11']],
    ['P32', 'pair-gate-routing', ['A14']],
    ['P33', 'unitary-controls', ['A13', 'A18']]
  ]) {
    assert.equal(byId[id].code, code);
    const proof = status.proofAudit.results[id];
    assert.equal(proof.proof, byId[id].mainProof);
    assert.deepEqual([...proof.arguments], laws);
    assert.deepEqual([...proof.inputs], laws);
    for (const law of laws) assert.equal(links[law.toLowerCase() + '>' + id].argument, true);
  }
});

test('laws inside laboratory records are listed for every result that assumes them', () => {
  const listed = {};
  for (const n of nodes.filter(n => n.unnamed)) {
    const { laws } = n.unnamed, { inputs } = status.proofAudit.results[n.id];
    laws.forEach(current);
    assert.ok(!laws.some(law => inputs.includes(law.toUpperCase())), n.code);
    (listed[laws.join(' ')] ??= []).push(+n.code.slice(1));
  }
  for (const codes of Object.values(listed)) codes.sort((a, b) => a - b);
  assert.deepEqual(listed, {
    'a1 a9 a10 a11': [1, 2, 4, 6, 7, 8, 9, 10, 13, 14, 16, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    'a1 a9 a11': [3, 32],
    'a1 a9 a11 a12 a13': [21, 35, 36]
  });
});

test('an open question counts as a complete statement only if its Lean target has no arguments', () => {
  for (const n of nodes.filter(n => n.k === 'op'))
    assert.equal(n.complete, targetSources.includes('\ndef ' + n.target + ' : Prop :='), n.code);
});

test('the essay, proof map and full theorem audit link to the current Lean statements', () => {
  const { createHash } = require('node:crypto');
  const { files, lines } = JSON.parse(read('info/lean-sources.json'));
  const buttons = [...read('info/essay.html').matchAll(/data-lean="([^"]+)"/g)].map(m => m[1]);
  const expected = new Set(buttons);
  for (const row of read('lean/results.tsv').trimEnd().split(/\r?\n/).slice(1)) {
    const [id, name, file] = row.split('\t');
    if (!id.startsWith('L')) expected.add(file.slice(0, -5) + ':' + name);
  }
  assert.deepEqual(expected, new Set(Object.keys(lines)));
  assert.equal(ctx.window.MAP_THEOREM_AUDIT.snapshot, status.proofAudit.snapshot);
  for (const { ref, line } of Object.values(ctx.window.MAP_THEOREM_AUDIT.conditions))
    assert.equal(lines[ref], line, ref);
  for (const node of nodes) for (const ref of node.lean || []) assert.ok(lines[ref], ref);
  for (const [ref, line] of ctx.window.MAP_THEOREMS) {
    if (lines[ref]) assert.equal(lines[ref], line, ref);
    lines[ref] = line;
  }
  const sources = new Map();
  for (const [file, revision] of Object.entries(files)) {
    const source = read('lean/' + file + '.lean');
    assert.equal(createHash('sha256').update(source).digest('hex').slice(0, 12), revision, file);
    sources.set(file, source.split('\n'));
  }
  for (const [ref, line] of Object.entries(lines)) {
    const [file, name] = ref.split(':');
    assert.ok(sources.get(file)?.[line - 1]?.includes(name.split('.').at(-1)), ref);
  }
  for (const id of ['deterministic-reference', 'pair-gate-routing', 'unitary-controls']) {
    const n = byId[id];
    assert.ok(lines[n.mainProof] && n.mathSteps?.length, id);
    for (const [, ref] of n.mathSteps) {
      assert.ok(lines[ref], ref);
      assert.equal(ctx.window.MAP_STEP_LINES[ref], lines[ref], ref);
    }
  }
});

test('retired result names resolve to the exact indexed Lean proof', () => {
  const refs = new Map();
  for (const [ref] of ctx.window.MAP_THEOREMS) {
    const key = theoremKey(ref);
    refs.set(key, (refs.get(key) || 0) + 1);
  }
  const active = new Set(nodes.filter(n => n.mainProof).map(n => theoremKey(n.mainProof)));
  for (const [id, [ref, title]] of Object.entries(archived)) {
    assert.ok(!byId[id] && !active.has(theoremKey(ref)), id);
    assert.ok(!ctx.window.MAP_REGISTRY[ref.split(':')[1]], id);
    assert.doesNotMatch(title, /^[MPU]\d+\b/);
    assert.equal(refs.get(theoremKey(ref)), 1, ref);
    assert.ok(title && fs.existsSync(path.join(__dirname, '../../lean', ref.split(':')[0] + '.lean')), ref);
    for (const prefix of ['', 'proofs/', 'research/', 'theorems/'])
      assert.equal(resolve(prefix + id, byId, topics), 'theorems/' + id);
  }
});

test('Fano’s inequality uses the entropy chain rule regardless of its current number', () => {
  assert.equal(byId['entropy-chain-rule'].mainProof, 'math/Fano:Theory.Fano.chain_rule');
  assert.equal(links['entropy-chain-rule>fano-inequality'].kind, 'proof');
});

test('M1–M128 are distinct from solved and open U numbers', () => {
  assert.equal(codeRange(nodes, 'M'), 'M1–M128');
  assert.equal(codeRange(nodes, 'P'), 'P1–P64');
  assert.equal(codeRange(nodes, 'U'), 'U1–U32');
  assert.equal(codeRange(nodes.filter(n => n.k === 'op'), 'U'), 'U1–U5, U7–U32');
  const id = 'kitaev-supersymmetry-restoration', n = byId[id];
  assert.equal(n.code, 'U6');
  assert.ok(n.solved && n.k === 'pr' && !n.target);
  assert.equal(nodes.filter(m => m.id.includes('kitaev')).length, 1);
  assert.deepEqual(Array.from(n.d).sort(), ['pauli-basis', 'tensor-product-adjoint']);
  for (const parent of n.d) assert.equal(links[parent + '>' + n.id].kind, 'proof');
  assert.match(n.math, /\\exists/);
  assert.doesNotMatch(n.math + n.g + n.x, /0\.4[67]\b/);
  assert.doesNotMatch(targetSources, /\bU6\b|namespace Kitaev\b|\bkitaevSupersymmetry\b/);
  assert.match(n.mainProof, /^(math|physics)\/KitaevStrict:Theory\.KitaevStrict\.first_zero_target$/);
  assert.match(n.proofPage, /oqm-b28\/blob\/[a-f0-9]{40}\/Kitaev\/Upper\/Result\.lean/);
  assert.ok(!tasks.some(t => t.id === id));
  assert.equal(status.history.at(-1).todoUnsolved, 31);
  assert.deepEqual(Array.from(nodes.filter(m => m.solved), m => m.code), ['U6']);
  assert.equal(resolve(n.code, byId, topics), id);
  assert.equal(resolve('theorems/' + n.code, byId, topics), 'theorems/' + id);
  for (const key of ['U6', 'u6', '@U6']) {
    assert.equal(resolve(resultCode(key), byId, topics), id);
  }
});

test('completed finite models remain accessible separately from the new open statements', () => {
  const proofs = new Set(ctx.window.MAP_THEOREMS.map(t => theoremKey(t[0])));
  const targets = targetSources;
  for (const [slug, name] of [
    ['singlet-four-point', 'singletFourPoint'],
    ['scalar-resolution', 'scalarResolution'],
    ['three-return-clock', 'threeReturnClock'],
    ['six-state-geometry', 'sixStateGeometry'],
    ['droplet-moment-threshold', 'dropletMomentThreshold'],
    ['finite-height-resolution', 'finiteHeightResolution'],
    ['moving-clock-density', 'movingClockDensity'],
    ['three-constant-recovery', 'threeConstantRecovery']
  ]) {
    const proof = byId[slug]?.mainProof || archived[slug]?.[0];
    assert.ok(proofs.has(theoremKey(proof)), slug);
    assert.ok(!targets.includes('def ' + name + ' '), name);
    assert.ok(!tasks.some(t => t.id === slug));
    if (byId[slug]) assert.match(byId[slug].code, /^M\d+$/);
  }
  for (let i = 24; i <= 32; ++i) {
    const code = 'U' + i;
    const q = byId[resolve(code, byId, topics)];
    assert.equal(q.k, 'op', code);
    assert.ok(q.math && q.notation && !q.solved && !q.mainProof, code);
    const file = tasks.find(t => t.id === q.id).targetFile;
    assert.equal(q.targetRef, file.slice(5, -5) + ':UnsolvedTargets.' + q.target);
    assert.ok(ctx.window.MAP_DECLS[q.targetRef].signature, code);
  }
});

test('only proved U nodes have edges, and each edge has Lean evidence', () => {
  const proved = nodes.filter(n => n.solved);
  for (const n of nodes.filter(n => n.k === 'op')) {
    assert.ok(!Object.keys(links).some(key => key.split('>').includes(n.id)), n.id);
  }
  for (const n of proved) {
    const audit = status.proofAudit.results[n.id];
    assert.equal(audit.proof, n.mainProof);
    assert.deepEqual(Array.from(audit.inputs), []);
    assert.equal(audit.logical, 7);
    assert.ok(n.d.some(id => /^M\d+$/.test(byId[id].code)), n.code);
    for (const id of n.d) {
      const evidence = links[id + '>' + n.id], parent = byId[id];
      if (parent.k === 'logic') {
        assert.equal(evidence.kind, 'logical');
        assert.deepEqual(Array.from(evidence.axioms), [parent.declaration]);
      } else {
        assert.equal(evidence.kind, 'proof');
        assert.equal(evidence.path[0], n.mainProof);
        assert.equal(evidence.path.at(-1), parent.mainProof);
      }
    }
  }
});

test('the About page shows the current proof counts before scripts load', () => {
  const about = read('info/index.html');
  const total = nodes.filter(n => n.k === 'pr').length;
  const math = nodes.filter(n => n.mathReview).length;
  for (const [group, count] of Object.entries({ total, math, physics: total - math }))
    assert.ok(about.includes('<span id="' + group + '-results">' + count + '</span>'), group);
});

test('Status, TODO, dependency links and article bookmarks use current IDs', () => {
  for (const t of tasks) current(t.parent);
  for (const id of Object.keys(status.firstChecked)) current(id);
  for (const [id, axioms] of Object.entries(status.leanAxioms)) {
    current(id);
    const inputs = [...axioms, ...status.constants[id]];
    inputs.forEach(current);
    const ordered = Object.keys(status.axiomPaths[id] || {}).sort((a, b) => a[0].localeCompare(b[0]) || +a.slice(1) - +b.slice(1));
    assert.deepEqual(ordered, inputs, id);
  }
  for (const id of Object.keys(status.axiomPaths)) current(id);
  for (const mod of status.modules) mod.boxes.forEach(current);
  for (const key of Object.keys(links)) {
    key.split('>').forEach(current);
    assert.equal(searchLink(key), key);
  }
  for (const file of ['info/index.html', 'info/essay.html', 'info/spheres.html', 'tools/checked.html']) {
    for (const [, id] of read(file).matchAll(/href="\.\.\/#theorems\/([\w-]+)"/g))
      assert.ok(Object.hasOwn(archived, id) || byId[id], id);
    for (const [, id] of read(file).matchAll(/href="\.\.\/#([\w-]+)"/g))
      if (!['map', 'research', 'proofs', 'theorems', 'unsolved', 'overview', 'list'].includes(id)) current(id);
  }
});

test('the essay uses the registered physics axiom numbers and separate experimental conditions', () => {
  const essay = read('info/essay.html');
  const entries = [...essay.matchAll(/<li id="([ae]\d+)"><a class="ax-id" href="([^"]+)"[^>]*>([AE]\d+)<\/a>/g)];
  const axioms = Array.from(nodes.filter(n => n.k === 'ax'), n => n.code);
  assert.deepEqual(entries.map(m => m[3]), [...axioms, 'E1', 'E2', 'E3', 'E4']);
  const conditions = read('lean/physics/ExperimentalConditions.lean').split(/\r?\n/);
  for (const [, id, href, code] of entries) {
    assert.equal(id, code.toLowerCase());
    if (code.startsWith('A')) {
      assert.equal(href, '../#' + id);
      assert.equal(byId[id].code, code);
    } else {
      const [, line] = href.match(/\/physics\/ExperimentalConditions\.lean#L(\d+)$/) || [];
      assert.ok(conditions[line - 1]?.startsWith('def ' + code + ' '), code);
    }
  }
  for (const [, target, label] of essay.matchAll(/href="#([ae]\d+)">([AE]\d+)<\/a>/g))
    assert.equal(target, label.toLowerCase());
});

test('Status shows each listed assumption once without changing proof status', () => {
  const expected = new Set(tasks.filter(t => t.section === 'Assumptions' &&
    byId[t.parent].k === 'as').map(t => t.parent));
  assert.deepEqual(Array.from(status.assumptionIds), [...expected]);
  const model = require('../model').build({ nodes, links, status, layout: require('../layout') });
  const all = model.ledger(), shown = model.ledger({ listedOnly: true });
  const ids = shown.columns.filter(d => d.type === 'as').map(d => d.id);
  const totals = status.assumptionIds.map(id => shown.rows.filter(r => r.marks.some(d => d.id === id)).length);
  assert.deepEqual([...totals], [...totals].sort((a, b) => b - a), 'TODO and Status put the most required inputs first');
  assert.equal(ids.length, expected.size);
  assert.deepEqual(new Set(ids), expected);
  const visible = new Set(shown.columns);
  assert.equal(shown.rows.length, all.rows.length);
  for (const [i, row] of shown.rows.entries()) {
    const full = all.rows[i];
    assert.equal(row.n, full.n);
    assert.equal(row.done, full.done, row.n.id);
    for (const field of ['marks', 'some'])
      assert.deepEqual(row[field], full[field].filter(d => visible.has(d)), row.n.id);
  }
  for (const d of shown.columns)
    assert.ok(shown.rows.some(r => r.marks.includes(d) || r.some.includes(d)), d.id);
  assert.ok(read('status/viz-ledger.js').includes('m.ledger({ listedOnly: true })'));
});

test('Status includes the exact MapID or link ID in hover text', () => {
  const env = vm.createContext({ window: { MAP_STATUS: status },
    document: { createElement: () => ({ getContext: () => null }) } });
  vm.runInContext(read('status/kit.js'), env);
  const { StatusKit: kit } = env.window;
  for (const node of nodes) assert.ok(kit.mapTitle(node.t, node.id).includes('<code>' + node.id + '</code>'));
  for (const key of Object.keys(links)) {
    assert.ok(kit.mapTitle('Link', ...key.split('>')).includes(key.replace('>', '&gt;')));
  }
});

test('the map shows every declaration type, named input and direct premise', () => {
  const { MAP_DECLS: declarations, MAP_INPUTS: inputs, MAP_LEAN: { snapshot } } = ctx.window;
  // The map links to the audited commit. Source lines can move on main.
  const files = new Map();
  function source(file) {
    if (!files.has(file)) {
      const text = snapshot ? require('node:child_process').execFileSync('git',
        ['show', snapshot + ':lean/' + file], { cwd: __dirname, encoding: 'utf8' }) : read('lean/' + file);
      files.set(file, text.split('\n'));
    }
    return files.get(file);
  }
  const layout = require('../layout');
  const graph = require('../model').build({ nodes, links, status, layout });
  const premises = nodes.filter(n => n.k === 'ax' || n.k === 'constant');
  const visible = new Set(layout.compute(nodes).edges.filter(e => !e.shortcut).map(e => e.from + '>' + e.to));
  for (const n of nodes) for (const ref of n.lean || []) {
    const d = declarations[ref];
    assert.ok(d.text && d.line > 0, ref);
    assert.ok(d.signature, ref);
    assert.equal(d.file, ref.split(':')[0] + '.lean');
    assert.ok(source(d.file)[d.line - 1]?.trim().length, ref);
    for (const hyp of d.hyps) {
      const src = declarations[hyp] || inputs[hyp];
      assert.ok(src?.text && src.line > 0, hyp);
      if (n.k !== 'pr' || !['theorem', 'lemma'].includes(d.kind)) continue;
      for (const premise of premises.filter(p => p.lean.includes(hyp)))
        assert.ok(graph.info[n.id].ancestors.has(premise.id), premise.id + ' in ' + ref);
    }
  }
  for (const n of premises) {
    assert.ok(graph.down[n.id]?.length, n.id);
    for (const edge of graph.down[n.id]) {
      assert.ok(visible.has(edge.key), edge.key);
      assert.equal(edge.kind, n.k === 'ax' ? 'premise' : 'numerical', edge.key);
      assert.equal(edge.path[0], byId[edge.to].mainProof);
      assert.equal(edge.path.at(-1), n.lean[0]);
      assert.deepEqual(edge.path, status.axiomPaths[edge.to][n.id]);
    }
  }
});

test('retired physics questions have no boxes and old bookmarks find the current list', () => {
  for (const id of ['scalar-dark-matter', 'heavy-neutrino-baryogenesis',
    'cosmological-constant-prediction', 'vacuum-energy-gravity']) {
    assert.ok(!byId[id] && !tasks.some(t => t.id === id));
    for (const prefix of ['', 'rq-', 'research/'])
      assert.equal(resolve(prefix + id, byId, topics), 'research/unsolved');
  }
  for (const id of ['open-math', 'open-physics']) assert.equal(resolve(id, byId, topics), 'unsolved');
  assert.equal(resolve('research/unsolved-pure', byId, topics), 'research/unsolved');
});

test('the latest Status snapshot counts the same proofs, dependencies and inputs as the map', () => {
  const current = status.history.at(-1);
  assert.equal(current.files, status.modules.length);
  assert.equal(current.theorems, ctx.window.MAP_THEOREMS.length);
  assert.equal(current.checked, nodes.filter(n => n.k === 'pr').length);
  assert.equal(current.todoAssumptions, nodes.filter(n => n.k === 'as').length);
  assert.equal(current.arrows, Object.keys(links).length);
  assert.equal(current.proofArrows, Object.values(links).filter(e => e.kind === 'proof').length);
  assert.equal(current.missingArrows, 0);
});

test('every public code opens its single registered item in the map and filters', () => {
  assert.equal(new Set(nodes.map(n => n.code)).size, nodes.length);
  const rows = read('lean/results.tsv').trim().split(/\r?\n/).slice(1).map(row => row.split('\t'));
  const codes = new Map(nodes.map(n => [n.code, n]));
  assert.equal(rows.filter(([tag]) => tag[0] !== 'E').length, nodes.length);
  for (const [code, name, file, slug] of rows) {
    const n = codes.get(code);
    if (code[0] === 'E') { assert.equal(n, undefined); continue; }
    assert.ok(n, code);
    for (const key of [code, code.toLowerCase()]) {
      assert.equal(resolve(key, byId, topics), n.id, key);
      assert.equal(resolve('theorems/' + key, byId, topics), 'theorems/' + n.id);
      if (/^[MPU]/.test(code)) {
        assert.equal(resultCode(key), code);
        assert.equal(resultCode('@' + key), code);
      }
    }
    if (isTarget(file)) {
      assert.equal(n.id, slug);
      assert.equal('UnsolvedTargets.' + n.target, name);
      assert.equal(n.k, 'op');
      assert.equal(n.mainProof, undefined);
      assert.equal(n.targetRef, file.slice(0, -5) + ':' + name);
      const target = ctx.window.MAP_DECLS[n.targetRef];
      assert.equal(target.kind, 'def');
      assert.equal(target.file, file);
      assert.equal(target.line, tasks.find(t => t.id === n.id).targetLine);
      assert.match(target.text, new RegExp('def ' + n.target + '\\b'));
      assert.match(target.signature, /\bProp$/);
      assert.ok(!Object.hasOwn(status.proofAudit.results, n.id));
    } else if (code.startsWith('L')) assert.equal(n.declaration, name);
    else {
      const ref = file.slice(0, -5) + ':' + name;
      assert.deepEqual([...n.lean], [ref]);
      if ('MPU'.includes(code[0])) {
        assert.equal(n.mainProof, ref);
        assert.equal(n.t, code + ' · ' + slug.replace(/[–—]/g, '-'));
      } else assert.equal(n.declaration, name);
    }
  }
});

test('only a complete math, physics or unsolved code triggers an exact result lookup', () => {
  for (const term of ['M', 'P0', 'U04', 'A1', 'C1', 'L3', 'M11 energy', 'maxwell', 'u1-test'])
    assert.equal(resultCode(term), '');
});

test('reading links exist and are distinct from proof evidence', () => {
  for (const n of nodes) {
    const related = n.related || [];
    assert.equal(related.length, new Set(related).size);
    for (const id of related) {
      assert.ok(id !== n.id && byId[id], id);
      if (n.k === 'op') assert.equal(byId[id].k, 'pr', id);
    }
    if (n.k === 'op') assert.equal(n.d.length, 0);
  }
});

test('reading links appear once in each direction even when both results name each other', () => {
  const env = vm.createContext({ window: { MAP_TASKS: [], MapIds: { archived, theoremKey } },
    document: { getElementById: () => null } });
  vm.runInContext(read('links.js'), env);
  vm.runInContext(read('map/catalogue.js'), env);
  const { related } = env.window.createCatalogue({ byId });
  for (const n of nodes) {
    const links = related.get(n.id) || [];
    assert.equal(links.length, new Set(links).size, n.id);
    for (const id of n.related || []) {
      assert.ok(links.includes(id));
      assert.ok(related.get(id).includes(n.id));
    }
  }
});
