#!/usr/bin/env node
// Compare claims and Lean statements, one proof at a time. Run check.js --strict first.
// Usage: node map/tools/audit.js [--all | data-1.js] [maxChars]
const vm = require('vm'), fs = require('fs'), path = require('path');
const { isThm, proofPath, premiseCheck } = require('./evidence.js');
const { STANDARD } = require('../model');
const { declarations, snapshot } = require('./decls.json');
const which = process.argv[2] || '--all', limit = Number(process.argv[3] || Infinity);
const w = {}, ctx = vm.createContext({ window: w }), selected = [];
for (const file of ['data-1.js', 'data-2.js', 'data-3.js', 'data-4.js', 'research.js', 'formal.js']) {
  const start = w.MAP_NODES?.length || 0;
  vm.runInContext(fs.readFileSync(path.join(__dirname, '..', file), 'utf8'), ctx);
  if (which === '--all' || file === which) selected.push(...w.MAP_NODES.slice(start));
}
const boxes = selected.filter(n => n.k === 'pr' || (n.k === 'ci' && n.lean?.length));
if (!boxes.length) throw Error('Select --all or a map data file');
const byId = Object.fromEntries(w.MAP_NODES.map(n => [n.id, n]));
const checked = new Set();
let paths = 0;
for (const n of boxes) {
  console.log('\n## ' + n.id + ' | ' + n.t);
  console.log('Claim:', n.x);
  if (n.g) console.log('Scope:', n.g);
  const parents = n.d.map(d => byId[d.replace(/~$/, '')]);
  const found = new Set();
  for (const r of n.lean) {
    const decl = w.MAP_DECLS[r];
    if (!decl) throw Error('Missing declaration ' + r);
    const sig = decl.text.replace(/^\s*\/--[\s\S]*?-\/\s*/, '').replace(/\s+/g, ' ');
    const name = r.split(':')[1].split('.').pop();
    if (!sig.includes(name)) throw Error('Missing statement ' + r);
    console.log('  ' + r + ' @ ' + decl.line, sig.length > limit ? sig.slice(0, limit) + ' …' : sig);
    if (!isThm(r)) continue;
    checked.add(r);
    const one = { k: 'pr', lean: [r] };
    for (const p of parents) {
      const link = w.MAP_LINKS[p.id + '>' + n.id];
      if (p.k === 'logic') {
        const used = declarations[r].logicalAxioms;
        if (snapshot && link.kind === 'logical' && link.snapshot === snapshot && link.callers.includes(r)) {
          found.add(p.id);
          paths++;
          console.log('    ' + p.id + ' source review at ' + snapshot);
          continue;
        }
        if (link.kind !== 'logical' || !link.callers.includes(r) || !Array.isArray(used) ||
            used.some(name => !STANDARD.includes(name) || !link.axioms.includes(name)))
          throw Error('Missing or invalid logical evidence for ' + r);
        found.add(p.id);
        paths++;
        console.log('    ' + p.id + ' uses ' + (used.join(', ') || 'none'));
        continue;
      }
      const input = link.kind === 'premise';
      const trace = input ? premiseCheck(p, one) : proofPath(p, one);
      if (!trace) continue;
      found.add(p.id);
      paths++;
      console.log('    ' + p.id + (input ? ' input ' : ' via ') + trace.slice(1).join(' → '));
    }
  }
  for (const p of parents) {
    if (['cited', 'open'].includes(w.MAP_LINKS[p.id + '>' + n.id]?.kind)) console.log('  Literature or open question:', p.id);
    else if (!found.has(p.id)) throw Error('No declaration supports ' + p.id + ' > ' + n.id);
  }
}
console.log('\nReviewed', boxes.length, 'boxes,', checked.size, 'distinct theorems,', paths, 'matches with incoming boxes.');
