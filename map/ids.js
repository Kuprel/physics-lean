/* Keep bookmarks, catalogue filters and first-proof dates across MapID changes.
   These are redirects only. Map nodes, proof edges and TODO use the current IDs. */
(function (root) {
  'use strict';
  const former = Object.freeze({
    // Former bookmarks for results that still exist
    'given-scalar-wedge-vacuum': 'scalar-wedge-vacuum',
    'given-history-translation-spectra': 'history-translation-spectra',
    'given-convergent-laboratory-data': 'convergent-laboratory-data',
    'given-stationary-horizon-geometry': 'stationary-horizon-geometry',
    'given-chiral-flux-balance': 'chiral-flux-balance',
    'given-chiral-measure-invariance': 'chiral-measure-invariance',
    'given-ryu-takayanagi': 'ryu-takayanagi',
    'given-jacobson-heat-law': 'jacobson-heat-law',
    'given-collider-response-scale': 'collider-response-scale',
    'given-action-symmetries': 'action-symmetries',
    'given-convergent-local-expansion': 'convergent-local-expansion',
    'given-stable-quadratic-energy': 'stable-quadratic-energy',
    'given-modular-spectrum': 'modular-spectrum',
    'given-observer-energy-positivity': 'observer-energy-positivity',
    'given-ads-einstein-equation': 'ads-einstein-equation',
    'given-horizon-thermometry': 'horizon-thermometry',
    'given-free-light-mode': 'free-light-mode',
    'given-scattering-process': 'scattering-process',
    'given-control-lifting': 'control-lifting',
    'given-stationary-time-law': 'stationary-time-law',
    'given-null-generator': 'null-generator',
    'given-two-derivative-electromagnetism': 'two-derivative-electromagnetism',
    'given-signal-access': 'signal-access',
    'given-inertial-frame-action': 'inertial-frame-action',
    'given-spacelike-commutation': 'spacelike-commutation',
    'given-single-sector': 'pure-state-reachability',
    'given-laboratory-dynamics': 'observed-laboratories',
    'given-single-level-face': 'single-level-face',
    'given-proper-level-faces': 'proper-level-faces',
    'given-pair-face-calibration': 'pair-face-calibration',
    'given-local-pair-actions': 'local-pair-actions',
    'given-pair-control-extension': 'pair-control-extension',
    'given-pair-paths': 'pair-paths',
    'given-register-calibration': 'register-calibration',
    'given-cast': 'fermion-family',
    'given-fermion-family': 'fermion-family',
    'given-vector-equation': 'two-derivative-electromagnetism',
    'given-local-heat': 'jacobson-heat-law',
    'given-horizon-fields': 'horizon-thermometry',
    'given-rt': 'ryu-takayanagi',
    'given-cardy': 'modular-spectrum',
    'given-cardy-state-count': 'modular-spectrum',
    'given-ads-gravity': 'ads-einstein-equation',
    // Lean results
    'given-pure-state-reachability': 'pure-state-reachability',
    'given-weighted-laboratories': 'weighted-laboratories',
    'given-exact-bit-tests': 'exact-bit-tests',
    'given-test-limit-closure': 'test-limit-closure',
    'given-finite-state-geometry': 'finite-state-geometry',
    'given-crossing': 'light-sheet-record-crossing',
    'given-light-sheet-record-crossing': 'light-sheet-record-crossing',
    'given-rays': 'light-sheet-regularity',
    'given-light-sheet-regularity': 'light-sheet-regularity',
    'given-two-derivatives': 'two-derivative-gravity',
    'given-two-derivative-gravity': 'two-derivative-gravity',
    'given-external-leg-factorization': 'external-leg-factorization',
    'complex-only': 'complex-state-count',
    'classical-bit': 'classical-bit-flip',
    'rotations': 'rotational-symmetries',
    'pole-turns': 'pole-stabilizers',
    'one-sphere': 'pure-state-sphere',
    'ball': 'bit-state-ball',
    'pole-flip': 'continuous-pole-flip',
    'link-needs-three': 'interacting-bit-dimension-bound',
    'odds-on-ball': 'bit-ball-probabilities',
    'quantum-model': 'qubit-model-witness',
    'three': 'three-dimensional-bit-ball',
    'qubit': 'bloch-ball-qubit',
    'pair-group': 'two-qubit-reversible-group',
    'many-bits': 'qubit-register-reconstruction',
    'quantum-theory': 'finite-quantum-reconstruction',
    'schrodinger': 'schrodinger-evolution',
    'continuous-lift': 'continuous-unitary-lift',
    'obeys-axioms': 'quantum-model-axioms',
    'perfect-capacity': 'perfect-readout-capacity',
    'pure-entropy': 'equal-subsystem-entropies',
    'same-odds': 'measurement-disturbance',
    'bell': 'singlet-chsh-violation',
    'locc': 'locc-entanglement',
    'no-signal': 'no-signalling',
    'universal': 'universal-two-qubit-interactions',
    'uncertainty': 'uncertainty-relation',
    'measured-uncertainty': 'position-momentum-uncertainty',
    'frames': 'inertial-frame-transformations',
    'top-speed': 'invariant-speed',
    'spinor-frames': 'lorentz-double-cover',
    'particle': 'massive-particle-representation',
    'particle-hilbert': 'particle-hilbert-spaces',
    'exchange': 'particle-exchange-sign',
    'half-steps': 'spin-quantization',
    'massless': 'helicity-reflection',
    'exclusion': 'pauli-exclusion',
    'spin-statistics': 'free-spin-statistics',
    'soft-factor': 'soft-emission-factor',
    'half-helicity': 'half-integer-helicity',
    'particle-labels': 'particle-representation-equivalence',
    'all-particles': 'positive-energy-classification',
    'charge': 'charge-conservation',
    'no-spin-three': 'higher-spin-soft-decoupling',
    'equivalence': 'universal-gravitational-coupling',
    'symmetry-group': 'charge-lie-algebra',
    'maxwell': 'flat-spacetime-maxwell',
    'range': 'yukawa-range',
    'weak-einstein': 'linearized-einstein-equation',
    'scalar-vertex': 'scalar-emission-vertex',
    'tree-poles': 'tree-level-soft-poles',
    'double-soft': 'double-soft-charge-closure',
    'spin-lift': 'projective-poincare-lift',
    'joint-momentum': 'joint-momentum-measure',
    'energy-cone': 'positive-energy-spectrum',
    'radiative-modes': 'physical-wave-polarizations',
    'curvature': 'einstein-tensor-conservation',
    'waves': 'light-and-gravity-wave-speed',
    'push-pull': 'electric-repulsion-gravitational-attraction',
    'maxwell-curved': 'curved-spacetime-maxwell',
    'first-order': 'einstein-tensor-linearization',
    'einstein': 'einstein-equation-from-action',
    'charges': 'charge-quantization-from-anomalies',
    'black-hole-radius': 'schwarzschild-radius',
    'planck': 'collider-gravity-bound',
    'gibbs': 'gibbs-entropy-maximum',
    'warm-horizons': 'horizon-temperature',
    'kms': 'kms-boundary-condition',
    'boson-mode': 'thermal-boson-occupation',
    'focusing': 'null-geodesic-focusing',
    'jacobson': 'jacobson-einstein-equation',
    'black-hole-temperature': 'hawking-temperature',
    'smallest-length': 'gravitational-resolution-limit',
    'quarter-area': 'black-hole-area-entropy',
    'field-variation': 'euler-lagrange-noether',
    'action-completion': 'spin-two-self-coupling',
    'weak-charges': 'weak-doublet-charges',
    'colour-singlet': 'colour-singlet-charges',
    'yukawa': 'neutral-yukawa-couplings',
    'null-pencil': 'null-geodesic-deviation',
    'maxwell-rays': 'maxwell-geometric-optics',
    'fock': 'fock-creation-annihilation',
    'free-field': 'free-lattice-field',
    'klein-gordon': 'klein-gordon-packets',
    'wave-equation': 'schrodinger-wave-equation',
    'exchange-force': 'static-source-interaction',
    'dirac': 'dirac-mass-shell',
    'gauge-principle': 'local-phase-invariance',
    'qed': 'quantum-electrodynamics',
    'coulomb': 'one-photon-coulomb-law',
    'hydrogen': 'hydrogen-spectrum',
    'g-two': 'electron-g-factor',
    'alpha': 'fine-structure-constant',
    'screen': 'null-screen-ricci-trace',
    'entropy-bound': 'light-sheet-entropy-bound',
    'equal-record': 'entropy-to-record-count',
    'sheet-count': 'light-sheet-record-bound',
    'H': 'conditional-area-bound',
    'bits': 'fixed-bit-density-obstruction',
    'saturation': 'horizon-bound-equality',
    'bekenstein': 'bekenstein-bound',
    'ads': 'anti-de-sitter-metric',
    'ads-scalar': 'ads-scalar-modes',
    'area-entanglement': 'ads-interval-entropy',
    'btz': 'rotating-btz-black-hole',
    'cardy': 'cardy-btz-entropy',
    'hawking-page': 'hawking-page-transition',
    'boundary-gravity': 'ads3-boundary-reconstruction',
    'boundary-stress': 'boundary-stress-to-metric',
    'central-charge': 'brown-henneaux-central-charge',
    'scalar-field': 'charged-scalar-field',
    'vacuum-normalization': 'scalar-vacuum-correlator',
    'compton-tree': 'tree-level-compton-scattering',
    'static-exchange': 'maxwell-static-exchange',
    'register-region': 'register-area-bound',
    'ads-rigidity': 'ads3-vacuum-rigidity',
    'propagators': 'free-propagator-limits',
    'occupation-basis': 'fock-occupation-basis',
    'dirac-soft': 'dirac-soft-photon-emission',
    'every-spin': 'general-spin-statistics',
    'anomalies': 'gauge-anomaly-cancellation',
    'formula': 'leading-gravity-matter-action',
    // Open problems
    'critical-ising': 'critical-3d-ising-limit',
    'atomic-scattering': 'atomic-radiative-decay',
    'imperfect-decoding': 'imperfect-decoding-entropy',
    'boundary-realization': 'bulk-boundary-stress-matching',
    'evaporation-unitarity': 'black-hole-evaporation-unitarity',
  });

  // Reclassified questions retain a permanent TODO ID and their original Lean statement.
  const proofTargets = Object.freeze({
    'cosmic-initial-conditions': { parent: 'gibbs-entropy-maximum', target: 'entropyArrow', aliases: [] },
    'planck-scale-graviton-dispersion': { parent: 'light-and-gravity-wave-speed', target: 'dispersion', aliases: ['planck-dynamics', 'planck-scale-physics'] },
    'strong-cp': { parent: 'electroweak-masses-and-mixing', target: 'strongCP', aliases: [] },
    'cp-violation-three-families': { parent: 'electroweak-masses-and-mixing', target: 'families', aliases: ['particle-content', 'why-this-cast'] },
    'single-measurement-outcome': { parent: 'projective-measurement', target: 'stableRecords', aliases: ['measurement-outcomes', 'measurement'] },
    'correlated-bath-heat-cost': { parent: 'gibbs-entropy-maximum', target: 'correlatedBaths', aliases: ['heat-cost'] },
    'majorana-charge-quantization': { parent: 'charge-quantization-from-anomalies', target: 'neutrinoCharges', aliases: ['neutrino-charges'] },
    'superposed-causal-orders': { parent: 'no-signalling', target: 'orderTest', aliases: ['superposed-orders', 'causal-order'] },
    'singlet-projective-visibility': { parent: 'noisy-chsh', target: 'visibility', aliases: ['projective-visibility'] },
  });
  const proofIds = new Map();
  for (const [id, item] of Object.entries(proofTargets))
    for (const key of [id, ...item.aliases]) proofIds.set(key, id);

  const canonical = id => Object.hasOwn(former, id) ? former[id] : id;
  const searches = new Map(Object.entries(former).map(([key, id]) => [key.toLowerCase(), id]));
  const searchId = term => searches.get(term.toLowerCase()) || term;
  const searchLink = term => term.split(/\s*(?:>|→)\s*/).map(searchId).join('>');
  // A complete result code selects one entry even when it prefixes other codes.
  const resultCode = term => /^@?[mpu][1-9]\d*$/i.test(term) ? term.replace(/^@/, '').toUpperCase() : '';
  // Registry codes start at 1 and are consecutive within each group.
  function codeRange(nodes, prefix) {
    const count = nodes.filter(n => n.code?.startsWith(prefix)).length;
    return count > 1 ? prefix + '1–' + prefix + count : count ? prefix + '1' : '';
  }

  // Old group and retired question links open the current list, without
  // assigning a retired question to an unrelated result or reusing its U number.
  const retired = new Set(['dark-sector', 'dark-matter', 'scalar-dark-matter',
    'baryon-asymmetry', 'heavy-neutrino-baryogenesis', 'cosmological-constant',
    'cosmological-constant-prediction', 'vacuum-energy', 'vacuum-energy-gravity']);
  function resolve(hash, byId, topics) {
    if (hash === 'open-math' || hash === 'open-physics') return 'unsolved';
    if (hash === 'research/unsolved-pure' || retired.has(hash.replace(/^(?:research\/)?(?:rq-)?/, '')))
      return 'research/unsolved';
    function node(key) {
      if (/^[lacmpu][1-9]\d*$/i.test(key)) {
        const n = Object.values(byId).find(n => n.code === key.toUpperCase());
        if (n) return n.id;
      }
      if (key.startsWith('rq-')) {
        const id = canonical(key.slice(3));
        if (byId[id]?.k === 'op' || id === 'jointly-accessible-records') return id;
      }
      return canonical(key);
    }
    const [view, target] = hash.split('/');
    const task = proofIds.get((target || view).replace(/^rq-/, ''));
    if (task) return view === 'theorems' ? 'theorems/' + proofTargets[task].parent : 'proofs/' + task;
    if (target && ['proofs', 'research', 'theorems'].includes(view)) return view + '/' + node(target);
    if (Object.hasOwn(topics, view)) {
      const group = topics[view];
      return group.length === 1 ? group[0] : 'research/' + view;
    }
    return node(view);
  }

  const api = { canonical, searchId, searchLink, resultCode, codeRange, resolve, former, proofTargets };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.MapIds = api;
})(typeof window === 'undefined' ? globalThis : window);
