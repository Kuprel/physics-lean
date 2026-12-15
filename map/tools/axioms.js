// Find a shortest checked path from a listed theorem to each mapped premise.
// The last step is a hypothesis match (a statement match for the setting).
// Earlier steps must come from proof bodies, never from a shared statement.
function proofInputs(nodes, decls) {
  const theorem = ref => ['theorem', 'lemma'].includes(decls[ref]?.kind);
  // Match in the same order as the map's direct premise checks. An example
  // on an axiom box is not itself an axiom.
  const inputs = nodes.filter(n => n.k === 'ax' || n.k === 'setting').map(n => ({
    id: n.id, field: n.k === 'ax' ? 'hyps' : 'stmt',
    names: (n.lean || []).filter(ref => !theorem(ref))
  }));
  return n => {
    const refs = n.mainProof ? [n.mainProof] : n.lean || [];
    const paths = {}, queue = refs.filter(theorem).map(ref => [ref]);
    const seen = new Set(queue.map(path => path[0]));
    for (const path of queue) {
      const ref = path.at(-1), d = decls[ref];
      if (theorem(ref)) {
        for (const {id, field, names} of inputs) {
          if (paths[id]) continue;
          const name = names.find(r => d[field].includes(r));
          if (name) paths[id] = [...path, name];
        }
      }
      for (const dep of d.uses) {
        if (seen.has(dep)) continue;
        seen.add(dep);
        queue.push([...path, dep]);
      }
    }
    return paths;
  };
}
module.exports = { proofInputs };
