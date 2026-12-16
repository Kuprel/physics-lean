// A proof link must traverse at least one edge in a compiled proof body.
const { declarations: decls } = require('./decls.json');
const isThm = ref => decls[ref] && ['theorem', 'lemma'].includes(decls[ref].kind);
function proofPath(a, b) {
  const targets = new Set((a.lean || []).filter(isThm));
  const queue = (b.lean || []).filter(isThm).map(ref => [ref]), seen = new Set();
  for (let i = 0; i < queue.length; i++) {
    const path = queue[i], ref = path[path.length - 1];
    if (path.length > 1 && targets.has(ref)) return path;
    if (seen.has(ref)) continue;
    seen.add(ref);
    for (const dep of decls[ref].uses) if (targets.has(dep) || !seen.has(dep)) queue.push(path.concat(dep));
  }
  return null;
}
// A theorem can construct a witness satisfying an input of a more general
// theorem. This is a premise match, never a call in the latter's proof body.
function providesPremise(a) {
  if (!a.provides) return false;
  const ref = a.suppliedBy || a.mainProof, proof = decls[ref];
  return a.k === 'pr' && a.lean.includes(ref) && isThm(ref) &&
    a.lean.includes(a.provides) && !isThm(a.provides) &&
    proof.results?.includes(a.provides) && !proof.hyps.includes(a.provides);
}

function premiseCheck(a, b) {
  if (b.k !== 'pr') return null;
  const inputs = providesPremise(a) ? [a.provides] : ['ax', 'as'].includes(a.k) ? a.lean : null;
  if (!inputs) return null;
  const { premisePath } = require('./axioms');
  for (const ref of (b.lean || []).filter(isThm)) {
    const path = premisePath(decls, ref, inputs);
    if (path) return [ref, ...path];
  }
  return null;
}
module.exports = { isThm, proofPath, premiseCheck, providesPremise };
