#!/usr/bin/env node
// The registry is shared by the Lean checks, the graph builder and the web page.
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const dir = path.resolve(__dirname, '..');
function registry(refs = {}) {
  const rows = fs.readFileSync(path.join(dir, '../lean/results.tsv'), 'utf8').trimEnd().split(/\r?\n/);
  const codes = {}, last = {};
  for (const row of rows.slice(1)) {
    const [code, declaration, file, note] = row.split('\t');
    const family = code[0];
    if (family === 'E') continue;
    const number = Number(code.slice(1)), previous = last[family] || 0;
    // U numbers survive a question's removal from the open list.
    if (!/^[LACMPU][1-9]\d*$/.test(code) ||
        (family === 'U' ? number <= previous : number !== previous + 1))
      throw Error('Unexpected result code ' + code);
    last[family] = number;
    const key = isTarget(file) ? note : declaration;
    if (!key || Object.hasOwn(codes, key)) throw Error('Invalid registry key ' + key);
    codes[key] = code;
    refs[code] = file.slice(0, -5) + ':' + declaration;
  }
  return codes;
}

function isTarget(file) {
  return file === 'math/UnsolvedTargets.lean' || file === 'physics/UnsolvedTargets.lean';
}

function publish(file, text, check = process.argv.includes('--check')) {
  const dest = path.join(dir, file);
  if (!check) fs.writeFileSync(dest, text);
  else if (fs.readFileSync(dest, 'utf8') !== text) throw Error('Regenerate map/' + file);
}

function loadMap(...extra) {
  const refs = {}, codes = registry(refs);
  const ctx = vm.createContext({ window: { MAP_RESULT_REFS: refs } });
  for (const file of ['data-1', 'data-2', 'data-3', 'data-4', 'research', 'sources', 'branches',
      'registry', ...extra, 'inputs']) {
    vm.runInContext(fs.readFileSync(path.join(dir, file + '.js'), 'utf8'), ctx, { filename: file + '.js' });
  }
  if (JSON.stringify(ctx.window.MAP_REGISTRY) !== JSON.stringify(codes))
    throw Error('Run node map/tools/registry.js to publish the current Lean registry');
  return ctx.window;
}

if (require.main === module) publish('registry.js',
  '/* Generated from lean/results.tsv by map/tools/registry.js. */\nwindow.MAP_REGISTRY = ' +
  JSON.stringify(registry(), null, 2) + ';\n');
module.exports = { dir, isTarget, loadMap, publish, registry };
