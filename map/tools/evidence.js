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
/* A premise is checked when a theorem named on the destination box takes one of the source's
   Lean names as a hypothesis (an axiom or an assumption), or uses it in its statement (the
   setting, which defines the objects). 'hyps' and 'stmt' come from MapIndex.lean; a
   conclusion of the form not P counts P as a hypothesis. The path is [theorem, name]. */
function premiseCheck(a, b) {
  if (!['setting', 'ax', 'as'].includes(a.k) || b.k !== 'pr') return null;
  const field = a.k === 'setting' ? 'stmt' : 'hyps';
  for (const ref of (b.lean || []).filter(isThm))
    for (const name of a.lean || []) if (decls[ref][field]?.includes(name)) return [ref, name];
  return null;
}
module.exports = { isThm, proofPath, premiseCheck };
