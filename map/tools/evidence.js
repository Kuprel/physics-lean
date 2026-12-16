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
/* Premises come from the selected theorem's hypotheses. A reference
   in a conclusion alone is insufficient. */
function premiseCheck(a, b) {
  if (!['ax', 'as'].includes(a.k) || b.k !== 'pr') return null;
  const { premisePath } = require('./axioms');
  for (const ref of (b.lean || []).filter(isThm)) {
    const path = premisePath(decls, ref, a.lean || []);
    if (path) return [ref, ...path];
  }
  return null;
}
module.exports = { isThm, proofPath, premiseCheck };
