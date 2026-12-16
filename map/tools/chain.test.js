const test = require('node:test');
const assert = require('node:assert/strict');
const { markBreaks } = require('./axioms');
const { build } = require('../model');

function chain(endpoint, caller = 'result') {
  const links = {
    'a>b': {kind: 'premise', path: ['first', 'axiom'], callers: ['first', 'alternate']},
    'b>c': {kind: 'proof', path: [caller, endpoint], callers: [caller]}
  };
  markBreaks(links, {
    middle: {uses: ['helper']}, helper: {uses: ['alternate']},
    unrelated: {uses: [], stmt: ['first']}
  });
  const nodes = [{id: 'a', k: 'ax'}, {id: 'b', k: 'pr'}, {id: 'c', k: 'pr', mainProof: 'result'}];
  const edges = [{from: 'a', to: 'b'}, {from: 'b', to: 'c'}];
  return build({nodes, links, layout: {compute: () => ({edges})}});
}

test('two checked steps through different theorems do not imply a continuous proof', () => {
  const m = chain('unrelated');
  assert.deepEqual(m.edges[1].breaks, ['a']);
  assert.equal(m.edges[1].dotted, true);
  assert.equal(m.edges[0].dotted, false);
  assert.equal(m.edges[1].kind, 'proof');
  assert.equal(m.unproven.length, 0);
  assert.equal(m.info.c.strict, false);
});

test('the same theorem, or an actual proof path through a helper, continues the chain', () => {
  for (const endpoint of ['first', 'middle']) {
    const e = chain(endpoint).edges[1];
    assert.equal(e.dotted, false);
    assert.deepEqual(e.breaks, []);
  }
});

test('an arrow into a different destination proof is dotted', () => {
  const e = chain('first', 'secondary').edges[1];
  assert.equal(e.otherProof, true);
  assert.equal(e.dotted, true);
});

test('an explicitly selected incoming proof cannot be replaced by another caller', () => {
  const links = {
    'a>b': {kind: 'proof', path: ['selected', 'a'], callers: ['selected', 'alternate']},
    'b>c': {kind: 'proof', path: ['result', 'alternate']}
  };
  markBreaks(links, {}, {b: {mainProof: 'selected'}});
  assert.deepEqual(links['b>c'].breaks, ['a']);
});

test('a partial break names only the input that is lost', () => {
  const links = {
    'a>b': {kind: 'proof', path: ['first', 'a']},
    'x>b': {kind: 'proof', path: ['second', 'x']},
    'b>c': {kind: 'proof', path: ['last', 'first']}
  };
  markBreaks(links, {});
  assert.deepEqual(links['b>c'].breaks, ['x']);
});

test('a longer continuous proof is used when available, respecting pinned endpoints', () => {
  const b = {lean: ['helper', 'first']};
  const decls = {
    last: {uses: ['helper', 'middle']}, middle: {uses: ['first']},
    first: {kind: 'theorem'}, helper: {kind: 'theorem'}
  };
  for (const pinned of [true, false]) {
    const links = {
      'a>b': {kind: 'proof', path: ['first', 'a']},
      'b>c': {kind: 'proof', path: ['last', 'helper']}
    };
    markBreaks(links, decls, {b, c: pinned ? {via: {b: 'helper'}} : {}});
    assert.deepEqual(links['b>c'].path, pinned ? ['last', 'helper'] : ['last', 'middle', 'first']);
    assert.deepEqual(links['b>c'].breaks, pinned ? ['a'] : undefined);
  }
});
