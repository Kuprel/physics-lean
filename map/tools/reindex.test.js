const test = require('node:test'), assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');

test('a partial index rebuild compiles and replaces exactly the files it must', () => {
  const run = spawnSync('python3', ['-B', 'test_reindex.py'], { cwd: __dirname, encoding: 'utf8' });
  assert.equal(run.status, 0, run.stderr);
});
