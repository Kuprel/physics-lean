#!/usr/bin/env node
// The registry is shared by the Lean checks, the graph builder and the web page.
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const dir = path.resolve(__dirname, '..');
function registry() {
  const rows = fs.readFileSync(path.join(dir, '../lean/results.tsv'), 'utf8').trimEnd().split(/\r?\n/);
  const codes = {}, counts = {};
  for (const row of rows.slice(1)) {
    const [code, declaration, , note] = row.split('\t');
    const family = code[0];
    if (family === 'E') continue;
    counts[family] = (counts[family] || 0) + 1;
    if (!/^[LACMPU]\d+$/.test(code) || code !== family + counts[family])
      throw Error('Unexpected result code ' + code);
    const key = family === 'U' ? note : declaration;
    if (!key || Object.hasOwn(codes, key)) throw Error('Invalid registry key ' + key);
    codes[key] = code;
  }
  return codes;
}

function publish(file, text, check = process.argv.includes('--check')) {
  const dest = path.join(dir, file);
  if (!check) fs.writeFileSync(dest, text);
  else if (fs.readFileSync(dest, 'utf8') !== text) throw Error('Regenerate map/' + file);
}

function loadMap(...extra) {
  const ctx = vm.createContext({ window: {} });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'sources', 'branches',
      'registry', ...extra, 'inputs']) {
    vm.runInContext(fs.readFileSync(path.join(dir, file + '.js'), 'utf8'), ctx, { filename: file + '.js' });
  }
  if (JSON.stringify(ctx.window.MAP_REGISTRY) !== JSON.stringify(registry()))
    throw Error('Run node map/tools/registry.js to publish the current Lean registry');
  return ctx.window;
}

if (require.main === module) publish('registry.js',
  '/* Generated from lean/results.tsv by map/tools/registry.js. */\nwindow.MAP_REGISTRY = ' +
  JSON.stringify(registry(), null, 2) + ';\n');
module.exports = { dir, loadMap, publish, registry };
