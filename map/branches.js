/* Subject navigation only. Open problems have their own visible groups in research.js. */
window.MAP_BRANCHES = [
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
      "given-control-lifting",
      "pure-state-reachability",
      "given-weight-calibration",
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
      "stone-generator": "Stone’s theorem"
    },
    more: [
      "lindblad-dynamics", "dyson-expansion", "adiabatic-evolution",
      "local-pair-actions",
      "pair-control-extension",
      "pair-paths",
      "register-calibration",
      "observed-laboratories",
      "test-limit-closure", "exact-bit-tests", "exact-laboratory-tests",
      "given-stationary-time-law", "finite-clock-law",
      "measurement-mixtures",
      "test-extension",
      "pair-trace-rule", "two-qubit-reversible-group", "shared-qubit-registers", "state-automorphisms", "matrix-reconstruction",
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
      "given-inertial-frame-action",
      "given-signal-access",
      "given-spacelike-commutation",
      "given-observer-energy-positivity",
      "forward-influence-cone",
      "generator-energy-floor",
      "signal-relay", "affine-lorentz-transformations", "frame-counterexamples", "rod-calibration", "poincare-cocycle",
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
      "positive-energy-families", "half-integer-helicity", "particle-exchange-sign", "pauli-exclusion", "given-free-field-modes",
      "given-convergent-laboratory-data", "given-history-translation-spectra", "laboratory-vacuum-reconstruction", "given-interacting-field-model", "given-paired-field-access", "given-spacelike-field-tests", "general-spin-statistics"
    ] },
  { title: "Free fields",
    landmarks: {
      "fock-creation-annihilation": "Fock space",
      "free-lattice-field": "Free lattice field",
      "one-particle-sector": "One quantum above the vacuum",
      "charged-scalar-field": "Charged scalar field",
      "scalar-vacuum-correlator": "Scalar vacuum normalization"
    },
    more: [
      "free-dirac-evolution", "dirac-cauchy-flux", "lattice-ground-state", "lattice-vacuum-limit",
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
      "given-scattering-process", "external-leg-factorization", "tree-level-soft-poles", "scalar-emission-vertex", "physical-wave-polarizations", "dirac-soft-photon-emission", "higher-spin-soft-decoupling", "given-two-derivative-electromagnetism",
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
      "given-fermion-family", "given-free-light-mode", "given-charged-species", "given-radiation-background",
      "given-chiral-measure-invariance", "given-polarization-intensities", "given-frame-detector-sources", "given-chiral-flux-balance",
      "given-neutral-decay-model", "given-electroweak-parameters", "electroweak-masses-and-mixing", "given-action-symmetries", "given-convergent-local-expansion", "gauge-anomaly-cancellation", "weak-doublet-charges", "colour-singlet-charges", "higgs-potential"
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
      "adm-mass", "spherical-vacuum", "schwarzschild-orbits",
      "given-static-response",
      "given-collision-tests",
      "static-signal-tail",
      "nonzero-matter-coupling",
      "given-stable-quadratic-energy", "given-collider-response-scale", "given-regular-metric-response", "given-wave-spectrum", "given-connected-collisions",
      "two-derivative-gravity", "spin-two-reciprocity", "euler-lagrange-noether", "spin-two-self-coupling", "einstein-tensor-linearization",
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
      "given-null-generator", "given-scalar-wedge-vacuum", "given-stationary-horizon-geometry",
      "null-screen-ricci-trace", "light-sheet-regularity", "maxwell-geometric-optics", "null-geodesic-focusing", "given-horizon-thermometry",
      "horizon-temperature", "kms-boundary-condition", "thermal-boson-occupation", "given-jacobson-heat-law", "jacobson-einstein-equation",
      "given-stationary-horizon-correlator", "gravitational-resolution-limit"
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
      "given-localized-record", "given-closed-entropy-current",
      "given-boltzmann-equation", "boltzmann-entropy-production", "given-gas-sheet-controls", "gas-light-sheet-bound",
      "given-radiation-profile", "given-radiation-cut", "radiation-entropy-flux-bounds",
      "given-entropy-flux-bounds", "entropy-to-record-count", "light-sheet-record-crossing", "given-fixed-area-capture", "given-capture-heat-bound",
      "fixed-bit-density-obstruction", "horizon-bound-equality", "given-isolated-rest-frame-slab", "given-opposing-light-sheets", "bekenstein-bound"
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
      "ads-scalar-modes", "given-ryu-takayanagi", "given-btz-thermal-reference", "given-modular-spectrum", "hawking-page-transition",
      "given-ads-einstein-equation", "boundary-stress-to-metric", "brown-henneaux-central-charge", "ads-killing-fields", "ads-vacuum-energy",
      "ads3-vacuum-rigidity"
    ] },
];
