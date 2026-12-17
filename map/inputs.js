/* Display registered inputs on the map while retaining the proof index's
   original identifiers for the status page and its historical snapshot. */
(() => {
  const nodes = window.MAP_NODES;
  const links = window.MAP_LINKS;
  const registry = window.MAP_REGISTRY;
  const R = String.raw;
  const descriptions = {
    propext: 'Propositional extensionality identifies logically equivalent propositions.',
    'Classical.choice': 'Classical choice selects an element of any nonempty type.',
    'Quot.sound': 'Quotient soundness identifies the images of related representatives in a quotient.'
  };
  const logic = window.MapModel.STANDARD.map((declaration, i) => {
    const code = registry[declaration];
    return { id: code.toLowerCase(), code, k: 'logic', c: i, r: 0,
      l: code + '|' + declaration, t: code + ' · ' + declaration,
      declaration, x: descriptions[declaration], d: [] };
  });
  const group = nodes.findIndex(n => n.id === 'lean-axioms');
  if (group >= 0) nodes.splice(group, 1, ...logic);
  for (const n of nodes) {
    if (n.k === 'op') n.code = registry[n.id];
    if (!n.d?.includes('lean-axioms')) continue;
    const key = 'lean-axioms>' + n.id;
    const evidence = links[key];
    const mask = window.MAP_STATUS.proofAudit.results[n.id]?.logical;
    const names = evidence?.axioms ?? (Number.isInteger(mask)
      ? window.MapModel.STANDARD.filter((_, i) => mask & (1 << i)) : null);
    // An aggregate review does not establish which individual axioms occur.
    n.d = n.d.filter(id => id !== 'lean-axioms');
    if (!names) n.pendingLogic = true;
    for (const source of logic) {
      if (!names?.includes(source.declaration)) continue;
      n.d.push(source.id);
      links[source.id + '>' + n.id] = { ...evidence, kind: 'logical', axioms: [source.declaration] };
    }
    delete links[key];
  }

  // Additional physical premises in lean/physics/Axioms.lean. Their
  // outgoing arrows must come from a new proof index.
  function premise(code, name, statement) {
    if (nodes.some(n => n.k === 'ax' && n.l.startsWith(code + '|'))) return;
    nodes.push({ id: code.toLowerCase(), k: 'ax', c: 0, r: 2,
      l: code + '|' + name, t: code + '. ' + name.replaceAll('|', ' '),
      declaration: 'Theory.Axioms.' + code, x: statement, d: [] });
  }
  premise('A27', 'Measurable|clock readings',
    'Finite sets of preparations and tests span their respective spaces. Their clock readings from a common origin are Borel measurable.');
  premise('A28', 'Repeatable energy|samples',
    'For each measured sample, one fixed generator permits arbitrarily many copies with arbitrarily small excess energy per copy above the vacuum baseline.');

  // Numerical inputs and scales from lean/physics/Constants.lean.
  function constant(name, declaration, scope, formula, inputs = []) {
    const code = registry['Theory.' + declaration];
    const id = code.toLowerCase(), title = name.replaceAll('|', ' ');
    nodes.push({
      id, code, k: inputs.length ? 'derived' : 'constant', c: 0, r: 1,
      l: code + '|' + name, t: code + ' · ' + title, s: 'Constants',
      declaration: 'Theory.' + declaration, x: scope, eq: formula, d: inputs
    });
    for (const from of inputs) links[from + '>' + id] = { kind: 'numerical' };
  }

  constant('Speed of light|in vacuum', 'Scales.c_SI',
    'The SI fixes the speed of light in vacuum exactly.', R`c = 299\,792\,458\ \mathrm{m/s}`);
  constant('Planck constant', 'QEDCoulomb.planckSI',
    'The SI fixes the Planck constant exactly.', R`h = 6.62607015\times 10^{-34}\ \mathrm{J\,s}`);
  constant('Elementary charge', 'QEDCoulomb.chargeSI',
    'The SI fixes the elementary charge exactly.', R`e = 1.602176634\times 10^{-19}\ \mathrm{C}`);
  constant('Gravitational|constant', 'Scales.G_SI',
    'The calculations use the measured central value of the gravitational constant.',
    R`G = 6.67430\times 10^{-11}\ \mathrm{m^3/(kg\,s^2)}`);
  constant('Vacuum permittivity', 'QEDCoulomb.permittivitySI',
    'The calculation uses the adjusted central value of the vacuum permittivity.',
    R`\varepsilon_0 = 8.8541878188\times 10^{-12}\ \mathrm{F/m}`);
  constant('Uncertainty in|permittivity', 'QEDCoulomb.permittivityUncertainty',
    'This is the reported standard uncertainty for C5. Using it as a bound requires an additional assumption.',
    R`u(\varepsilon_0) = 1.4\times 10^{-21}\ \mathrm{F/m}`);
  constant('Hydrogen mass', 'Charges.hydrogenMassSI',
    'The hydrogen example uses a rounded atomic mass.', R`m_{\mathrm{H}} = 1.6735\times 10^{-27}\ \mathrm{kg}`);
  constant('Collision energy', 'Scales.colliderGeV',
    'The collider example uses a collision energy of 13.6 TeV.', R`E = 13\,600\ \mathrm{GeV}`);
  constant('Horizon radius', 'Edge.radiusSI',
    'The horizon example uses this radius to estimate the number of qubits.', R`R = 1.7\times 10^{26}\ \mathrm{m}`);
  constant('Reduced Planck|constant', 'Scales.hbar_SI',
    'Divide the Planck constant by twice π.', R`\hbar = \frac{h}{2\pi}`, ['c2']);
  constant('One GeV in joules', 'Scales.GeV',
    'One gigaelectronvolt is the energy an elementary charge gains across one billion volts.',
    R`1\ \mathrm{GeV} = 10^9 e\cdot 1\ \mathrm{V} = 1.602176634\times 10^{-10}\ \mathrm{J}`, ['c3']);
  constant('Coulomb constant', 'Charges.coulombSI',
    'The Coulomb constant follows from the vacuum permittivity.', R`k_e = \frac{1}{4\pi\varepsilon_0}`, ['c5']);
  constant('Squared Planck|energy', 'PlanckResponse.planckSq',
    'The squared Planck energy combines the speed of light, the gravitational constant and the reduced Planck constant.',
    R`E_{\mathrm P}^2 = \frac{\hbar c^5}{G}`, ['c1', 'c4', 'c10']);

  // These arrows record the inputs to numerical examples, separately from
  // the proof index. They do not claim a Lean theorem calls a new definition.
  const examples = {
    'fine-structure-constant': ['c1', 'c2', 'c3', 'c5', 'c6'],
    'planck-units': ['c1', 'c4', 'c10', 'c11'],
    'gravitational-resolution-limit': ['c1', 'c4', 'c10'],
    'fixed-bit-density-obstruction': ['c1', 'c4', 'c9', 'c10'],
    'collider-response-scale': ['c13'],
    'collider-gravity-bound': ['c8', 'c11']
  };
  for (const n of nodes) {
    for (const from of examples[n.id] || []) {
      n.d.push(from);
      links[from + '>' + n.id] = { kind: 'numerical' };
    }
  }
})();
