/* Bind display codes from the Lean registry. One result means one proof.
   Open questions use slugs. Solved questions keep their U code and link a proof. */
(() => {
  const registry = window.MAP_REGISTRY;
  // A published map follows its compiled snapshot. A fresh build reads
  // locations from the registry, including targets that changed layers.
  const checked = new Map(Object.keys(window.MAP_DECLS || {}).map(ref => [ref.split(':')[1], ref]));
  const steps = new Map(Object.keys(window.MAP_STEP_LINES || {}).map(ref => [ref.split(':')[1], ref]));
  const byId = new Map(window.MAP_NODES.map(n => [n.id, n]));
  for (const n of byId.values()) n.d = [];
  for (const key of Object.keys(window.MAP_LINKS || {})) {
    const [from, to] = key.split('>');
    if (!byId.has(from) || !byId.has(to)) throw Error('Unknown proof link ' + key);
    byId.get(to).d.push(from);
  }
  for (const n of window.MAP_NODES) {
    const key = n.k === 'op' ? n.id : n.k === 'pr' ? n.mainProof.split(':')[1] : n.declaration;
    n.code = registry[key];
    // A target has a compiled declaration, but cannot serve as a proof.
    if (n.k === 'op')
      n.targetRef = checked.get('UnsolvedTargets.' + n.target) || window.MAP_RESULT_REFS?.[n.code];
    if (n.k === 'pr') {
      n.mainProof = checked.get(key) || window.MAP_RESULT_REFS?.[n.code] || n.mainProof;
      for (const step of n.mathSteps || []) step[1] = steps.get(step[1].split(':')[1]) || step[1];
      n.lean = [n.mainProof];
      n.solved = n.code?.startsWith('U');
      n.mathReview = n.code?.startsWith('M') || n.solved;
      if (n.solved) n.r = questionRow;
    }
    if (n.k === 'pr' || n.k === 'op') n.t = n.code + ' · ' + n.t;
  }
})();
