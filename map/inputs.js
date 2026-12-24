/* Bind display codes from the Lean registry. One result means one proof.
   Open questions use slugs. Solved questions keep their U code and link a proof. */
(() => {
  const registry = window.MAP_REGISTRY;
  // A published map follows its compiled snapshot. A fresh build reads
  // locations from the registry, including targets that changed layers.
  const checked = new Map(Object.keys(window.MAP_DECLS || {}).map(ref => [ref.split(':')[1], ref]));
  const steps = new Map(Object.keys(window.MAP_STEP_LINES || {}).map(ref => [ref.split(':')[1], ref]));
  // The audit finds a law by its name, A1 to A25. These Lean types state laws without it,
  // so a physics result that takes one of them also assumes the laws listed here.
  const unnamed = [
    { types: ['Reconstruction.Experiments', 'OperationalEntropy.Experiments', 'Reconstruction.Measurements', 'Laboratory.Labs'],
      laws: ['A1', 'A9', 'A10', 'A11'], say: list => `The laboratory record in this theorem also contains ${list}.` },
    { types: ['WeightedPreparations'], laws: ['A1', 'A9', 'A10', 'A11'],
      say: list => `The theorem also takes ${list} in weighted form, as its hypotheses a1, a7, a8, and a9.` },
    { types: ['QubitFromModel.Model'], laws: ['A1', 'A9', 'A11', 'A12', 'A13'],
      say: list => `The model of the bit and the pair in this theorem also contains ${list}. ` +
        'It takes further facts as given, such as a compact state space and one state for each certain answer.' },
    { types: ['ManyTables.Tables'], laws: ['A1', 'A9', 'A11'],
      say: list => `The joint tables in this theorem also contain ${list}.` }
  ];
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
    // A target has a compiled declaration, but cannot serve as a proof. One of type Prop
    // is a complete statement. The others are conditions on data that they take as arguments.
    if (n.k === 'op') {
      n.targetRef = checked.get('UnsolvedTargets.' + n.target) || window.MAP_RESULT_REFS?.[n.code];
      n.complete = window.MAP_DECLS?.[n.targetRef]?.signature === 'Prop';
    }
    if (n.k === 'pr') {
      n.mainProof = checked.get(key) || window.MAP_RESULT_REFS?.[n.code] || n.mainProof;
      for (const step of n.mathSteps || []) step[1] = steps.get(step[1].split(':')[1]) || step[1];
      n.lean = [n.mainProof];
      n.solved = n.code?.startsWith('U');
      n.mathReview = n.code?.startsWith('M') || n.solved;
      const types = (window.MAP_DECLS?.[n.mainProof]?.hyps || []).map(ref => ref.split(':Theory.')[1]);
      const found = n.code?.startsWith('P') && unnamed.find(u => u.types.some(t => types.includes(t)));
      if (found) n.unnamed = { laws: found.laws.map(code => code.toLowerCase()),
        say: found.say(new Intl.ListFormat('en').format(found.laws)) };
      if (n.solved) n.r = questionRow;
    }
    if (n.k === 'pr' || n.k === 'op') n.t = n.code + ' · ' + n.t;
  }
})();
