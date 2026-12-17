// Search actual hypotheses first, then the checked fields of a bundle.
function premisePath(decls, ref, names) {
  const hyps = decls[ref].hyps || [];
  for (const name of names) if (hyps.includes(name)) return [name];
  for (const hyp of hyps) {
    const parts = decls[hyp]?.components;
    if (parts) for (const name of names) if (parts[name]) return parts[name];
  }
  return null;
}

function mappedInputs(nodes, decls) {
  const theorem = ref => ['theorem', 'lemma'].includes(decls[ref]?.kind);
  // Match in the same order as the map's direct premise checks. An example
  // on an axiom box is not itself an axiom.
  return nodes.filter(n => n.k === 'ax').map(n => ({
    id: n.id,
    names: (n.lean || []).filter(ref => !theorem(ref))
  }));
}

// Find a shortest checked path from a listed theorem to each mapped premise.
// The last step is a hypothesis match.
// Earlier steps must come from proof bodies, never from a shared statement.
function proofInputs(nodes, decls) {
  const theorem = ref => ['theorem', 'lemma'].includes(decls[ref]?.kind);
  const inputs = mappedInputs(nodes, decls);
  return n => {
    const refs = n.mainProof ? [n.mainProof] : n.lean || [];
    const paths = {}, queue = refs.filter(theorem).map(ref => [ref]);
    const seen = new Set(queue.map(path => path[0]));
    for (const path of queue) {
      const ref = path.at(-1), d = decls[ref];
      if (theorem(ref)) {
        for (const {id, names} of inputs) {
          if (paths[id]) continue;
          const match = premisePath(decls, ref, names);
          if (match) paths[id] = [...path, ...match];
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

// An arrow can be checked in isolation yet fail to extend the preceding
// arrow. Start at the exact theorem used on the middle box and follow
// proof bodies only. Another theorem on that box may prove the same step,
// so allow any caller that passed the incoming arrow's endpoint checks.
function markBreaks(links, declarations, byId = {}) {
  const incoming = new Map();
  for (const [key, link] of Object.entries(links)) {
    if (!link.path) continue;
    const [from, to] = key.split('>');
    if (!incoming.has(to)) incoming.set(to, []);
    const pinned = byId[to]?.mainProof || Array.isArray(byId[to]?.via?.[from]);
    const callers = pinned || !link.callers?.length ? [link.path[0]] : link.callers;
    incoming.get(to).push({from, callers});
  }
  for (const [key, link] of Object.entries(links)) {
    if (link.kind !== 'proof' || !link.path) continue;
    const [from, to] = key.split('>');
    const previous = incoming.get(from);
    if (!previous) continue;
    function missed(endpoint) {
      const used = new Set([endpoint]);
      for (const ref of used) for (const dep of declarations[ref]?.uses || []) used.add(dep);
      return previous.filter(p => !p.callers.some(r => used.has(r))).map(p => p.from);
    }
    let breaks = missed(link.path.at(-1));
    // The shortest path might stop at an unrelated helper. If the same
    // caller uses another listed theorem that continues strictly more
    // of the incoming steps, show that path. Never change a pinned use.
    const source = byId[from], pinned = byId[to]?.via?.[from];
    if (breaks.length && source && !pinned && link.path.at(-1) !== source.mainProof) {
      const listed = new Set(source.lean);
      const queue = [[link.path[0]]], seen = new Set(queue[0]);
      for (const path of queue) {
        for (const dep of declarations[path.at(-1)]?.uses || []) {
          if (seen.has(dep)) continue;
          seen.add(dep);
          const candidate = [...path, dep];
          queue.push(candidate);
          if (!listed.has(dep) || !['theorem', 'lemma'].includes(declarations[dep]?.kind)) continue;
          const next = missed(dep);
          if (next.length < breaks.length && next.every(id => breaks.includes(id))) {
            link.path = candidate;
            breaks = next;
          }
        }
        if (!breaks.length) break;
      }
    }
    if (breaks.length) link.breaks = breaks;
  }
}
module.exports = { proofInputs, markBreaks, premisePath, mappedInputs };
