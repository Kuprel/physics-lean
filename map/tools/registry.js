#!/usr/bin/env node
// Publish the map's labels from lean/results.tsv without assigning new IDs.
// Run node map/tools/registry.js when the registry changes.
const fs = require('node:fs');
const path = require('node:path');
const map = path.resolve(__dirname, '..');
const rows = fs.readFileSync(path.join(map, '../lean/results.tsv'), 'utf8').trimEnd().split(/\r?\n/);
const registry = {};
for (const row of rows.slice(1)) {
  const [id, declaration, file, note] = row.split('\t');
  if (!/^[LCU]\d+$/.test(id)) continue;
  const key = id.startsWith('U') ? note : declaration;
  registry[key] = id;
}
fs.writeFileSync(path.join(map, 'registry.js'),
  '/* Generated from lean/results.tsv by map/tools/registry.js. */\nwindow.MAP_REGISTRY = ' +
  JSON.stringify(registry, null, 2) + ';\n');
