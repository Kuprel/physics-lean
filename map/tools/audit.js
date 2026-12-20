#!/usr/bin/env node
// Inspect the statement, mathematical hypotheses and checked sources together.
// Examples: node map/tools/audit.js M95 P1     node map/tools/audit.js --all
const { loadMap } = require('./registry');
const { MAP_NODES: nodes, MAP_STATUS: status, MAP_DECLS: decls } = loadMap('formal', 'status-data');
const results = nodes.filter(n => n.k === 'pr');
const args = process.argv.slice(2);
if (!args.length) {
  console.log('Pass one or more M, P or solved U codes, result slugs or --all.');
  process.exit(0);
}
const selected = args.includes('--all') ? results : args.map(id => {
  const n = results.find(n => n.id === id || n.code === id.toUpperCase());
  if (!n) throw Error('Unknown map result ' + id);
  return n;
});
for (const n of selected) {
  const d = decls[n.mainProof], a = status.proofAudit.results[n.id];
  if (!d?.signature || a.proof !== n.mainProof) throw Error('Rebuild the map before reviewing ' + n.id);
  console.log('\n' + n.t + ' (' + n.id + ')');
  for (const s of [n.x, n.g, n.math || n.eq]) if (s) console.log(s);
  console.log(d.file + ':' + d.line, a.proof.split(':')[1], '\n' + d.signature);
  console.log('Lean:', status.proofAudit.standard.filter((_, i) => a.logical & (1 << i)).join(', ') || 'none');
  for (const [label, proof] of n.mathSteps || []) console.log('Math ·', label, '·', proof);
  for (const tag of a.inputs) {
    const path = status.axiomPaths[n.id][tag.toLowerCase()];
    console.log(tag, a.arguments.includes(tag) ? 'in arguments' : 'other reference', path.join(' → '));
  }
}
