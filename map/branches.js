/* Subject navigation only. Open problems have their own visible groups in research.js. */
window.MAP_BRANCHES = [
  { title: "Algebra and symmetry",
    landmarks: {
      "invariant-inner-product": "Invariant inner products",
      "multiplicative-power-law": "Integer power laws",
      "haar-invariance": "Haar measure",
      "forward-differences": "Finite differences",
      "permutation-characters": "Permutation characters"
    },
    more: ["ratio-squeeze", "multiplicative-logarithm", "integer-exponent", "haar-positivity", "linear-functional-rigidity", "upper-triangle", "self-adjoint-real-form", "transposition-sign", "character-uniqueness", "word-permutation-invariance", "skew-sum", "su-two-radial"] },
  { title: "Matrices and operators",
    landmarks: {
      "hermitian-spectral-theorem": "Spectral theorem",
      "hermitian-dimensions": "Hermitian dimensions",
      "unitary-logarithm": "Unitary logarithms",
      "robertson-inequality": "Robertson inequality",
      "positive-kernel-exponential": "Positive kernels"
    },
    more: ["hermitian-exponential", "hermitian-decomposition", "special-unitary-log", "commutator-bound", "positive-trace-pairing", "orthogonal-mixture", "positive-rank-one", "positive-kernel-powers", "positive-kernel-limit", "trace-overlaps", "partial-trace-test"] },
  { title: "Analysis",
    landmarks: {
      "stone-unitary-group": "Stone’s theorem",
      "differentiate-integrals": "Parameter integrals",
      "even-taylor-bound": "Taylor bounds for even maps",
      "complex-sinh-zeros": "Zeros of hyperbolic sine",
      "dense-generator": "Dense generator domains"
    },
    more: ["orbit-integral", "translate-derivative", "adjoint-orbit", "orbit-domain", "unitary-self-adjoint", "quadratic-lower-bound", "complex-sinh", "exchange-subspace", "banach-group-generator", "integral-log-ratio", "odd-even-derivatives", "line-derivatives", "quadratic-remainder", "cubic-remainder", "compact-integrable", "integral-derivative"] },
  { title: "Geometry and variation",
    landmarks: {
      "matrix-differentiation": "Matrix derivatives",
      "levi-civita": "Levi-Civita connection",
      "contracted-bianchi": "Contracted Bianchi identity",
      "first-variation": "First variation",
      "cone-affine": "Affine maps on cones"
    },
    more: ["cone-null-shifts", "cone-additivity", "cone-span", "matrix-derivation", "curvature-bianchi", "curvature-skew", "bianchi-identities", "ricci-symmetry", "matrix-riccati", "skew-double-divergence", "variational-parts", "box-divergence", "stationary-integrals", "closed-surface-flux"] },
  { title: "Probability and information",
    landmarks: {
      "shannon-maximum": "Maximum entropy",
      "fano-inequality": "Fano’s inequality",
      "network-cut-theorem": "Network cuts",
      "relative-entropy-positive": "Relative entropy",
      "matrix-strong-subadditivity": "Strong subadditivity"
    },
    more: ["network-matching", "uniform-entropy", "entropy-tangent", "partial-trace-spectra", "spectral-entropy", "convex-x-log-x", "matrix-purification", "equal-trace-entropies", "diagonal-entropy", "classical-subadditivity", "entropy-chain-rule", "matrix-subadditivity", "decoding-information", "matrix-entropy-triangle", "variational-entropy", "klein-inequality"] },
  { title: "Physical laws",
    landmarks: {
      "no-link-no-signalling": "Causality and signalling",
      "energy-per-copy": "Energy per copy",
      "photon-gauge-symmetry": "Photon gauge symmetry",
      "gas-four-momentum-balance": "Four-momentum conservation",
      "photon-field-covariance": "Covariance of the photon field"
    },
    more: ["massless-mode-criterion", "stationary-packet-covariance", "spectral-mass-mixture"] },
  { title: "Geometry of a bit",
    landmarks: {
      "bit-state-ball": "The bit is a ball",
      "three-dimensional-bit-ball": "A three-dimensional ball",
      "bloch-ball-qubit": "The ball is a qubit",
      "two-qubits": "Two-qubit states",
      "qubit-model-witness": "The qubit model"
    },
    more: [
      "sector-label-obstruction",
      "finite-state-geometry",
      "weighted-laboratories",
      "paths-to-device-names",
      "control-lifting",
      "pure-state-reachability",
      "weight-calibration",
      "single-level-face",
      "proper-level-faces",
      "pair-face-calibration",
      "preparation-and-test",
      "state-separation",
      "reachable-pure-bits", "product-preparation-basis", "finite-locality",
      "compact-reversible-symmetries", "conditional-states", "product-state-preparation", "complex-state-count", "bit-dimension-count",
      "classical-bit-flip", "pure-boundary-states", "rotational-symmetries", "rotation-weight-planes", "transitive-sphere-actions",
      "pole-stabilizers", "pure-state-sphere", "continuous-pole-flip", "interacting-bit-dimension-bound", "bit-ball-probabilities",
      "swap-cnot"
    ] },
  { title: "Quantum systems",
    landmarks: {
      "qubit-register-reconstruction": "Registers of bits",
      "finite-quantum-reconstruction": "Finite quantum theory",
      "perfect-readout-capacity": "Perfect readout",
      "schrodinger-evolution": "Schrödinger’s equation",
      "pair-trace-rule": "The two-qubit Born rule"
    },
    more: [
      "lindblad-dynamics", "dyson-expansion", "adiabatic-evolution",
      "local-pair-actions",
      "pair-control-extension",
      "pair-paths",
      "register-calibration",
      "observed-laboratories",
      "test-limit-closure", "exact-bit-tests", "exact-laboratory-tests",
      "stationary-time-law", "finite-clock-law",
      "measurement-mixtures",
      "test-extension",
      "stone-generator", "two-qubit-reversible-group", "shared-qubit-registers", "state-automorphisms", "matrix-reconstruction",
      "quantum-model-axioms", "continuous-unitary-lift", "universal-two-qubit-interactions", "uncertainty-relation", "position-momentum-uncertainty"
    ] },
  { title: "Quantum information",
    landmarks: {
      "projective-measurement": "Projective measurement",
      "singlet-chsh-violation": "CHSH violation",
      "no-signalling": "No signalling",
      "quantum-entropy": "The entropy of quantum states",
      "strong-subadditivity": "Strong subadditivity"
    },
    more: [
      "quantum-channel-representations", "quantum-error-correction", "quantum-erasure-capacity", "quantum-broadcasting",
      "schumacher-compression",
      "measurement-disturbance", "tsirelson-bound", "noisy-chsh", "locc-entanglement", "purification",
      "equal-subsystem-entropies", "subadditivity", "araki-lieb", "conditional-entropy", "gibbs-entropy-maximum"
    ] },
  { title: "Spacetime and spin",
    landmarks: {
      "inertial-frame-transformations": "One frame constant",
      "invariant-speed": "Invariant speed",
      "mass-shell": "Energy and momentum from the free action",
      "lorentz-double-cover": "Two lifts of a spacetime motion",
      "spin-quantization": "Spin comes in half steps"
    },
    more: [
      "jointly-accessible-records", "helicity-parity-pair",
      "signal-access", "signal-relay", "inertial-frame-action",
      "observer-energy-positivity",
      "forward-influence-cone", "spacelike-commutation",
      "generator-energy-floor",
      "affine-lorentz-transformations", "frame-counterexamples", "rod-calibration", "poincare-cocycle",
      "polarization-shift", "projective-poincare-lift", "joint-momentum-measure", "positive-energy-spectrum"
    ] },
  { title: "Particle families",
    landmarks: {
      "massive-particle-representation": "Massive particles",
      "helicity-reflection": "Massless helicities",
      "continuous-spin": "Continuous spin",
      "positive-energy-classification": "Particle classification",
      "free-spin-statistics": "Spin and statistics"
    },
    more: [
      "fermi-gas-limits",
      "particle-hilbert-spaces", "momentum-frame-equivalence", "particle-irreducibility", "particle-representation-equivalence", "continuous-spin-labels",
      "positive-energy-families", "half-integer-helicity", "particle-exchange-sign", "pauli-exclusion", "free-field-modes",
      "convergent-laboratory-data", "history-translation-spectra", "laboratory-vacuum-reconstruction", "interacting-field-model", "paired-field-access", "spacelike-field-tests", "general-spin-statistics"
    ] },
  { title: "Quantum fields",
    landmarks: {
      "fock-creation-annihilation": "Fock space",
      "free-lattice-field": "Free lattice field",
      "one-particle-sector": "One quantum above the vacuum",
      "charged-scalar-field": "Free charged scalar field",
      "scalar-vacuum-correlator": "Scalar vacuum normalization"
    },
    more: [
      "free-dirac-evolution", "dirac-cauchy-flux", "lattice-ground-state", "lattice-vacuum-limit", "quartic-scalar-field",
      "massless-scalar-limit", "quantized-maxwell-field", "wightman-reconstruction", "vacuum-cyclicity",
      "lattice-dynamics", "lattice-dispersion", "klein-gordon-packets", "dirac-packets", "schrodinger-wave-equation",
      "static-source-interaction", "dirac-mass-shell", "yukawa-range", "free-propagator-limits", "fock-occupation-basis"
    ] },
  { title: "Forces and QED",
    landmarks: {
      "soft-emission-factor": "The factor for emitting a soft carrier",
      "charge-conservation": "Charge conservation",
      "flat-spacetime-maxwell": "Maxwell’s equations",
      "quantum-electrodynamics": "Quantum electrodynamics",
      "hydrogen-spectrum": "Hydrogen’s energy levels"
    },
    more: [
      "scattering-flux", "optical-theorem", "perturbative-wick", "ward-takahashi",
      "soft-infrared", "klein-nishina", "lepton-scattering", "electromagnetic-form-factors",
      "qed-renormalization", "uehling-potential", "phase-charge", "maxwell-potentials",
      "retarded-maxwell", "yang-mills-equations", "flux-quantization", "ring-current",
      "hall-conductance", "wilson-lattice", "gauge-vertices", "brst-identity",
      "scattering-process", "external-leg-factorization", "tree-level-soft-poles", "scalar-emission-vertex", "physical-wave-polarizations", "dirac-soft-photon-emission", "higher-spin-soft-decoupling", "two-derivative-electromagnetism", "free-light-mode",
      "double-soft-charge-closure", "charge-lie-algebra", "local-phase-invariance", "tree-level-compton-scattering", "maxwell-static-exchange",
      "one-photon-coulomb-law", "electron-shells", "electron-g-factor", "fine-structure-constant", "electric-repulsion-gravitational-attraction"
    ] },
  { title: "Matter and charge",
    landmarks: {
      "pair-freeze-out": "Pair annihilation and freeze-out",
      "anomaly-traces": "Anomaly traces",
      "charge-quantization-from-anomalies": "Charge quantization",
      "neutral-yukawa-couplings": "Allowed Yukawa couplings",
      "leading-gravity-matter-action": "Low-energy action"
    },
    more: [
      "fermion-family", "charged-species", "radiation-background",
      "chiral-measure-invariance", "polarization-intensities", "regulated-anomaly-tests", "frame-detector-sources", "chiral-flux-balance",
      "neutral-decay-model", "electroweak-parameters", "electroweak-masses-and-mixing", "action-symmetries", "convergent-local-expansion", "gauge-anomaly-cancellation", "weak-doublet-charges", "colour-singlet-charges", "higgs-potential"
    ] },
  { title: "Gravity and actions",
    landmarks: {
      "universal-gravitational-coupling": "Universal coupling",
      "linearized-einstein-equation": "Weak gravity",
      "einstein-tensor-conservation": "Curvature: why Einstein’s tensor is conserved",
      "einstein-equation-from-action": "Einstein’s equation",
      "lorentz-force": "Lorentz force"
    },
    more: [
      "normal-coordinates", "natural-gravity-tensors", "gravitational-boundary-action", "einstein-initial-data",
      "adm-mass", "spherical-vacuum", "schwarzschild-orbits", "null-dust-vacuum-shift",
      "static-response",
      "collision-tests", "connected-collisions",
      "static-signal-tail",
      "nonzero-matter-coupling",
      "stable-quadratic-energy", "collider-response-scale", "wave-spectrum",
      "regular-metric-response", "two-derivative-gravity", "spin-two-reciprocity", "euler-lagrange-noether", "spin-two-self-coupling", "einstein-tensor-linearization",
      "light-and-gravity-wave-speed", "curved-spacetime-maxwell", "maxwell-action", "planck-units", "heavy-mass-expansion",
      "collider-gravity-bound"
    ] },
  { title: "Rays and horizons",
    landmarks: {
      "geodesic-motion": "Geodesic motion",
      "null-geodesic-deviation": "Local focusing",
      "schwarzschild-radius": "Schwarzschild radius",
      "hawking-temperature": "Hawking temperature",
      "black-hole-area-entropy": "Black-hole entropy"
    },
    more: [
      "null-generator", "scalar-wedge-vacuum", "stationary-horizon-geometry",
      "null-screen-ricci-trace", "light-sheet-regularity", "maxwell-geometric-optics", "null-geodesic-focusing", "scalar-null-entropy", "stationary-null-focusing", "horizon-thermometry",
      "horizon-temperature", "kms-boundary-condition", "thermal-boson-occupation", "jacobson-heat-law", "jacobson-einstein-equation",
      "stationary-horizon-correlator", "gravitational-resolution-limit"
    ] },
  { title: "Area bounds",
    landmarks: {
      "light-sheet-entropy-bound": "Light-sheet entropy",
      "light-sheet-record-bound": "Light-sheet count",
      "capture-record-bound": "Capture bound",
      "conditional-area-bound": "Area-limited information",
      "register-area-bound": "Area bound for a finite register"
    },
    more: [
      "null-slab-entropy",
      "imperfect-decoding-entropy",
      "localized-record", "closed-entropy-current",
      "boltzmann-equation", "boltzmann-entropy-production", "gas-sheet-controls", "gas-light-sheet-bound",
      "radiation-profile", "radiation-cut", "radiation-entropy-flux-bounds",
      "entropy-flux-bounds", "entropy-to-record-count", "light-sheet-record-crossing", "fixed-area-capture", "capture-heat-bound",
      "fixed-bit-density-obstruction", "horizon-bound-equality", "isolated-rest-frame-slab", "opposing-light-sheets", "bekenstein-bound"
    ] },
  { title: "AdS and holography",
    landmarks: {
      "anti-de-sitter-metric": "Anti-de Sitter space in any dimension",
      "rotating-btz-black-hole": "A rotating black hole in AdS₃",
      "ads3-boundary-reconstruction": "Boundary gravity",
      "cardy-btz-entropy": "Cardy entropy",
      "ads-interval-entropy": "Entanglement and area"
    },
    more: [
      "ads-scalar-modes", "ryu-takayanagi", "btz-thermal-reference", "modular-spectrum", "hawking-page-transition",
      "ads-einstein-equation", "boundary-stress-to-metric", "brown-henneaux-central-charge", "ads-killing-fields", "ads-vacuum-energy",
      "ads3-vacuum-rigidity"
    ] },
];
