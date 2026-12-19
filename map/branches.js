/* Reading groups. Only compiled proof terms create dependency arrows. */
window.MAP_BRANCHES = [
  {
    "title": "Symmetry and operators",
    "landmarks": {
      "hermitian-spectral-theorem": "Spectral theorem",
      "invariant-inner-product": "Invariant inner product",
      "gram-extension": "Gram isometry",
      "orthogonal-mixture": "Spectral mixture"
    },
    "more": [
      "positive-trace-pairing",
      "multiplicative-power-law",
      "unitary-logarithm"
    ]
  },
  {
    "title": "Time and dynamics",
    "landmarks": {
      "stone-unitary-group": "Stone’s theorem",
      "stationary-clock-test": "Clock stationarity",
      "dyson-expansion": "Dyson evolution",
      "schrodinger-wave-equation": "Schrödinger evolution"
    },
    "more": [
      "lindblad-dynamics",
      "from-clock-readings",
      "schrodinger-evolution"
    ]
  },
  {
    "title": "Geometry and variation",
    "landmarks": {
      "levi-civita": "Levi-Civita connection",
      "contracted-bianchi": "Contracted Bianchi identity",
      "stationary-integrals": "Euler–Lagrange equation",
      "euler-lagrange-noether": "Noether’s identity"
    },
    "more": [
      "bianchi-identities"
    ]
  },
  {
    "title": "Quantum states",
    "landmarks": {
      "bit-state-ball": "Bit geometry",
      "bloch-ball-qubit": "Three-dimensional bit",
      "two-qubits": "Two qubits",
      "finite-quantum-reconstruction": "Finite quantum theory"
    },
    "more": [
      "positive-differences",
      "three-dimensional-bit-ball",
      "complex-state-count",
      "deterministic-reference",
      "pair-gate-routing",
      "unitary-controls",
      "shared-qubit-registers",
      "qubit-register-reconstruction"
    ]
  },
  {
    "title": "Measurement",
    "landmarks": {
      "pair-trace-rule": "Born rule",
      "uncertainty-relation": "Uncertainty principle",
      "projective-measurement": "Projective measurement",
      "perfect-readout-capacity": "Readout capacity"
    },
    "more": [
      "pair-control-extension"
    ]
  },
  {
    "title": "Quantum correlations",
    "landmarks": {
      "classical-chsh": "Classical CHSH bound",
      "singlet-chsh-violation": "Singlet correlations",
      "no-signalling": "No signalling",
      "tsirelson-bound": "Tsirelson bound"
    },
    "more": [
      "locc-entanglement",
      "quantum-broadcasting"
    ]
  },
  {
    "title": "Entropy and equilibrium",
    "landmarks": {
      "spectral-entropy": "Matrix entropy",
      "relative-entropy-positive": "Relative entropy",
      "matrix-strong-subadditivity": "Strong subadditivity",
      "shannon-maximum": "Shannon entropy bound"
    },
    "more": [
      "matrix-purification",
      "quantum-free-energy",
      "equal-trace-entropies",
      "variational-entropy",
      "strong-subadditivity",
      "gibbs-entropy-maximum"
    ]
  },
  {
    "title": "Channels and coding",
    "landmarks": {
      "quantum-channel-representations": "Quantum channels",
      "schumacher-compression": "Schumacher compression",
      "quantum-error-correction": "Five-qubit code",
      "holevo-bound": "Holevo bound"
    },
    "more": [
      "quantum-pinsker"
    ]
  },
  {
    "title": "Space and time",
    "landmarks": {
      "affine-lorentz-transformations": "Lorentz geometry",
      "inertial-frame-transformations": "Relativistic boosts",
      "mass-shell": "Energy and momentum",
      "lorentz-double-cover": "Spin double cover"
    },
    "more": [
      "minkowski-polarization",
      "forward-influence-cone",
      "inertial-frame-action",
      "positive-energy-spectrum",
      "repeatability-positivity"
    ]
  },
  {
    "title": "Particles and spin",
    "landmarks": {
      "spin-quantization": "Spin quantization",
      "pauli-exclusion": "Pauli exclusion",
      "free-spin-statistics": "Spinor exchange",
      "positive-energy-classification": "Particle classification"
    },
    "more": [
      "joint-momentum-measure",
      "particle-representation-equivalence",
      "general-spin-statistics",
      "massive-little-group"
    ]
  },
  {
    "title": "Quantum fields",
    "landmarks": {
      "fock-commutator": "Fock commutator",
      "wightman-reconstruction": "Vacuum reconstruction",
      "vacuum-cyclicity": "Reeh–Schlieder theorem",
      "quartic-scalar-field": "Interacting scalar field"
    },
    "more": [
      "dirac-clifford",
      "quantized-maxwell-field",
      "detector-covariance"
    ]
  },
  {
    "title": "Electromagnetism",
    "landmarks": {
      "spacelike-commutation": "Spacelike commutation",
      "quantum-electrodynamics": "Gauge invariance",
      "one-photon-coulomb-law": "Coulomb potential",
      "hydrogen-spectrum": "Hydrogen spectrum"
    },
    "more": [
      "massless-mode-criterion",
      "free-light-mode",
      "electric-repulsion-gravitational-attraction",
      "fine-structure-constant"
    ]
  },
  {
    "title": "Symmetries and forces",
    "landmarks": {
      "charge-conservation": "Charge conservation",
      "soft-emission-factor": "Soft emission",
      "yang-mills-equations": "Yang–Mills equations",
      "charge-quantization-from-anomalies": "Charge quantization"
    },
    "more": [
      "hall-conductance",
      "wilson-lattice",
      "ward-takahashi",
      "gauge-anomaly-cancellation"
    ]
  },
  {
    "title": "Electroweak theory",
    "landmarks": {
      "higgs-potential": "Higgs potential",
      "electroweak-masses-and-mixing": "Electroweak mixing",
      "anomaly-traces": "Anomaly cancellation",
      "neutral-yukawa-couplings": "Yukawa couplings"
    },
    "more": [
      "weak-doublet-charges"
    ]
  },
  {
    "title": "Gravity and scales",
    "landmarks": {
      "natural-gravity-tensors": "Lovelock theorem",
      "einstein-equation-from-action": "Einstein equation",
      "spherical-vacuum": "Spherical vacuum geometry",
      "planck-units": "Planck length"
    },
    "more": [
      "einstein-tensor-conservation",
      "geodesic-motion",
      "lorentz-force",
      "universal-gravitational-coupling",
      "planck-energy",
      "collider-response-scale"
    ]
  },
  {
    "title": "Horizons",
    "landmarks": {
      "raychaudhuri": "Raychaudhuri equation",
      "hawking-temperature": "Hawking temperature",
      "black-hole-area-entropy": "Area entropy",
      "jacobson-einstein-equation": "Einstein from heat balance"
    },
    "more": [
      "horizon-temperature",
      "schwarzschild-radius",
      "horizon-qubit-scale"
    ]
  },
  {
    "title": "Information and geometry",
    "landmarks": {
      "light-sheet-entropy-bound": "Light sheet entropy",
      "bekenstein-bound": "Bekenstein bound",
      "quantum-area-bound": "Quantum decoding",
      "shrinking-reference": "Decoupling near the center"
    },
    "more": [
      "trace-decoupling",
      "entropy-to-record-count"
    ]
  },
  {
    "title": "Holography and duality",
    "landmarks": {
      "ryu-takayanagi": "Replica area formula",
      "boundary-privacy": "Reconstruction and privacy",
      "holographic-entropy": "Holographic entropy",
      "vacuum-dictionary": "Vacuum correlations"
    },
    "more": [
      "thermal-recovery-pair",
      "holographic-relative-entropy",
      "two-thermal-tests",
      "dense-field-dictionary"
    ]
  }
];
