/* A well-formed statement and a checked solution give different evidence.
   Only solved problems also belong in the proof and axiom tables. */
(() => {
  const K = window.StatusKit;
  const problems = model => model.nodes.filter(n => n.code.startsWith('U'))
    .sort((a, b) => Number(a.code.slice(1)) - Number(b.code.slice(1)));

  window.StatusPage.add({
    id: 'problems', order: 6, short: 'Lean checks for U problems',
    title: ({ model }) => 'Verification of ' + window.MapIds.codeRange(problems(model), 'U'),
    lede({ model }) {
      const all = problems(model), solved = all.filter(n => n.solved);
      const open = all.length - solved.length, complete = all.filter(n => n.complete).length;
      const proofs = solved.length === 1 ? 'the proof of ' + solved[0].code : solved.length + ' proofs';
      return 'Lean verified ' + proofs + ' and checks that each of the ' + open + ' open problems is well formed. ' +
        complete + ' are complete propositions. The other ' + (open - complete) +
        ' are conditions on data that a solution must construct first. ' +
        'Select a title for its mathematical definition or a source link for the exact Lean declaration.';
    },
    render(el, { model, status }) {
      const list = K.el('ol', { class: 'problem-checks' });
      for (const n of problems(model)) {
        const ref = n.targetRef || n.mainProof;
        const decl = window.MAP_DECLS[ref];
        const verified = status.proofAudit.results[n.id]?.proof === ref;
        if (!decl?.signature || (n.solved ? !verified : decl.kind !== 'def'))
          throw Error('Missing Lean check for ' + n.code);
        const label = verified ? 'Proof verified' : n.complete ? 'Open · complete statement' : 'Open · condition on data';
        const href = window.ProofLinks.lean(decl.file, decl.line, status.proofAudit.snapshot);
        list.append(K.el('li', { 'data-code': n.code }, [
          K.el('a', { href: K.mapLink(n.id), class: 'problem-name', text: n.t }),
          K.el('span', { class: verified ? 'verified' : 'open', text: label }),
          K.el('a', { href, text: 'Lean source', title: ref.split(':')[1],
            'aria-label': n.code + ' Lean source, line ' + decl.line })
        ]));
      }
      el.append(list);
    }
  });
})();
