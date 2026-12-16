/* Keep bookmarks, catalogue filters and first-proof dates across MapID changes.
   These are redirects only. Map nodes, proof edges and TODO use the current IDs. */
(function (root) {
  'use strict';
  const former = Object.freeze({
    // Assumptions
    'given-field': 'given-free-field-modes',
    'given-particle-content': 'pair-freeze-out',
    'given-cast': 'given-fermion-family',
    'given-vector-equation': 'given-two-derivative-electromagnetism',
    'given-local-heat': 'given-jacobson-heat-law',
    'given-horizon-fields': 'given-horizon-thermometry',
    'given-horizon-state': 'given-stationary-horizon-correlator',
    'given-entropy-flow': 'given-entropy-flux-bounds',
    'given-capture': 'given-fixed-area-capture',
    'given-slab': 'given-opposing-light-sheets',
    'given-rt': 'given-ryu-takayanagi',
    'given-cardy': 'given-modular-spectrum',
    'given-cardy-state-count': 'given-modular-spectrum',
    'given-ads-gravity': 'given-ads-einstein-equation',
    'given-heat': 'given-capture-heat-bound',
    'given-btz': 'given-btz-thermal-reference',
    // Setting and axioms
    'setting': 'experimental-setting',
    'A1': 'a1-finiteness',
    'A2': 'a2-local-tomography',
    'A3': 'a3-subspaces',
    'A4': 'a4-continuous-reversibility',
    'A5': 'a5-all-measurements',
    'S1': 's1-relativity',
    'S2': 's2-locality',
    'S3': 's3-stability',
    'S4': 's4-gravity',
    // Lean results
    'given-crossing': 'light-sheet-record-crossing',
    'given-light-sheet-record-crossing': 'light-sheet-record-crossing',
    'given-rays': 'light-sheet-regularity',
    'given-light-sheet-regularity': 'light-sheet-regularity',
    'given-two-derivatives': 'two-derivative-gravity',
    'given-two-derivative-gravity': 'two-derivative-gravity',
    'given-spin-two-reciprocity': 'spin-two-reciprocity',
    'given-external-leg-factorization': 'external-leg-factorization',
    'complex-only': 'complex-state-count',
    'count': 'bit-dimension-count',
    'classical-bit': 'classical-bit-flip',
    'pure-surface': 'pure-boundary-states',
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
    'frame-independence': 'momentum-frame-equivalence',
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
    'massive-response': 'heavy-mass-expansion',
    'weak-charges': 'weak-doublet-charges',
    'colour-singlet': 'colour-singlet-charges',
    'yukawa': 'neutral-yukawa-couplings',
    'null-pencil': 'null-geodesic-deviation',
    'maxwell-rays': 'maxwell-geometric-optics',
    'fock': 'fock-creation-annihilation',
    'free-field': 'free-lattice-field',
    'one-particle': 'one-particle-sector',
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
    'area-capacity': 'capture-record-bound',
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
    'ads-killing': 'ads-killing-fields',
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
    'distinct-models': 'energy-ratios-across-models',
    'planck-dynamics': 'planck-scale-graviton-dispersion',
    'nine-axiom-model': 'gravity-coupling-from-nine-axioms',
    'critical-ising': 'critical-3d-ising-limit',
    'atomic-scattering': 'atomic-radiative-decay',
    'dark-matter': 'scalar-dark-matter',
    'baryon-asymmetry': 'heavy-neutrino-baryogenesis',
    'cosmological-constant': 'vacuum-energy-gravity',
    'area-bound': 'area-bound-from-nine-axioms',
    'sheet-completeness': 'light-sheet-completeness',
    'black-hole-capture': 'capture-with-backreaction',
    'imperfect-decoding': 'imperfect-decoding-entropy',
    'boundary-realization': 'bulk-boundary-stress-matching',
    'evaporation-unitarity': 'black-hole-evaporation-unitarity',
  });

  // Reclassified questions retain a permanent TODO ID and their original Lean statement.
  const proofTargets = Object.freeze({
    'cp-violation-three-families': { parent: 'leading-gravity-matter-action', target: 'families', aliases: ['particle-content', 'why-this-cast'] },
    'single-measurement-outcome': { parent: 'projective-measurement', target: 'stableRecords', aliases: ['measurement-outcomes', 'measurement'] },
    'correlated-bath-heat-cost': { parent: 'capture-record-bound', target: 'correlatedBaths', aliases: ['heat-cost'] },
    'majorana-charge-quantization': { parent: 'charge-quantization-from-anomalies', target: 'neutrinoCharges', aliases: ['neutrino-charges'] },
    'superposed-causal-orders': { parent: 'no-signalling', target: 'orderTest', aliases: ['superposed-orders', 'causal-order'] },
    'jointly-accessible-records': { parent: 'signal-relay', target: 'jointRecords', aliases: ['joint-records'] },
    'singlet-projective-visibility': { parent: 'noisy-chsh', target: 'visibility', aliases: ['projective-visibility'] },
  });
  const proofIds = new Map();
  for (const [id, item] of Object.entries(proofTargets))
    for (const key of [id, ...item.aliases]) proofIds.set(key, id);

  const canonical = id => Object.hasOwn(former, id) ? former[id] : id;
  const searches = new Map(Object.entries(former).map(([key, id]) => [key.toLowerCase(), id]));
  const searchId = term => searches.get(term.toLowerCase()) || term;
  const searchLink = term => term.split(/\s*(?:>|→)\s*/).map(searchId).join('>');

  function resolve(hash, byId, topics) {
    function node(key) {
      if (key.startsWith('rq-')) {
        const id = canonical(key.slice(3));
        if (byId[id]?.k === 'op') return id;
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

  const api = { canonical, searchId, searchLink, resolve, former, proofTargets };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.MapIds = api;
})(typeof window === 'undefined' ? globalThis : window);
