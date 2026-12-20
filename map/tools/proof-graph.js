#!/usr/bin/env node
// Run after leanindex.py. Write one JSON line per named proof, including
// private lemmas and isolated vertices. Paths run from user to prerequisite.
const { readLeanIndex, fullProofGraph } = require('./theorem-audit');
const { declarations } = readLeanIndex();
const { edges, removed } = fullProofGraph(declarations);
let kept = 0;
for (const [proof, dependencies] of edges) {
  kept += dependencies.size;
  const paths = Array.from(dependencies.values());
  process.stdout.write(JSON.stringify({ proof, paths }) + '\n');
}
console.error(edges.size + ' proofs, ' + kept + ' links, ' + removed + ' transitive links omitted');
