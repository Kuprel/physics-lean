/* Reading groups. Only compiled proof terms create dependency arrows. */
window.MAP_BRANCHES = [
  {
    "title": "Linear algebra",
    "landmarks": {
      "hermitian-spectral-theorem": "Eigenbasis",
      "gram-extension": "Matching inner products",
      "invariant-inner-product": "Haar average",
      "hermitian-decomposition": "Matrix split",
      "haar-invariance": "Haar symmetry"
    },
    "more": [
      "bit-state-ball"
    ]
  },
  {
    "title": "Quantum states",
    "landmarks": {
      "positive-trace-pairing": "Trace pairing",
      "orthogonal-mixture": "Projector sum",
      "positive-differences": "Differences of positive states",
      "unitary-logarithm": "Unitary log",
      "kraus-positivity": "Kraus positivity"
    },
    "more": [
      "multiplicative-power-law",
      "hermitian-exponential",
      "special-unitary-log",
      "three-dimensional-bit-ball",
      "bloch-ball-qubit"
    ]
  },
  {
    "title": "Operators",
    "landmarks": {
      "stone-unitary-group": "Stone theorem",
      "unitary-self-adjoint": "Self-adjoint generator",
      "orbit-integral": "Orbit integral",
      "dense-generator": "Dense domain",
      "uncertainty-relation": "Uncer­tainty"
    },
    "more": [
      "spectral-continuity",
      "from-clock-readings"
    ]
  },
  {
    "title": "Canonical motion",
    "landmarks": {
      "stone-von-neumann": "Stone–von Neumann theorem",
      "weyl-propagator": "Canonical quantization",
      "schrodinger-wave-equation": "Schrödinger evolution in L²",
      "physical-weyl": "Weyl operators in SI units",
      "weak-momentum": "Momentum domain"
    },
    "more": [
      "schrodinger-regularity",
      "schrodinger-irreducibility",
      "schrodinger-evolution"
    ]
  },
  {
    "title": "Oscillation and scattering",
    "landmarks": {
      "sharp-line-uncertainty": "Sharp uncertainty",
      "oscillator-levels": "Oscillator levels",
      "gaussian-oscillator": "Gaussian motion",
      "scattering-wave-limits": "Wave operators"
    },
    "more": [
      "born-amplitude"
    ]
  },
  {
    "title": "Time and clocks",
    "landmarks": {
      "stationary-clock-test": "When a clock has a Hamiltonian",
      "finite-clock-law": "Clock law",
      "affine-lorentz-transformations": "From worldlines to Poincaré maps",
      "relay-cone": "Relaying light signals",
      "inertial-frame-action": "Frame changes preserve causality"
    },
    "more": [
      "forward-influence-cone",
      "rod-calibration",
      "causal-commutation"
    ]
  },
  {
    "title": "Registers",
    "landmarks": {
      "tensor-product-multiplication": "Tensor multiplication",
      "tensor-product-adjoint": "Tensor adjoint",
      "pauli-basis": "Pauli basis",
      "two-qubits": "Two qubits",
      "finite-quantum-reconstruction": "Finite quantum reconstruction"
    },
    "more": [
      "pauli-orthogonality",
      "pair-gate-routing",
      "unitary-controls",
      "shared-qubit-registers",
      "qubit-register-reconstruction",
      "pair-control-extension"
    ]
  },
  {
    "title": "State transformations",
    "landmarks": {
      "classical-bit-flip": "Pure bit states",
      "matrix-effects": "Matrix effects",
      "unitary-action-on-rays": "Unitary ray action",
      "state-automorphisms": "Two-bit symmetries"
    },
    "more": [
      "circuit-implementation"
    ]
  },
  {
    "title": "Local tests",
    "landmarks": {
      "projective-measurement": "Repeatability and the Lüders rule",
      "quantum-channel-representations": "The channel criterion",
      "lindblad-dynamics": "Lindblad flow",
      "pair-trace-rule": "Born rule",
      "measurement-disturbance": "Measurement disturbance"
    },
    "more": [
      "deterministic-reference",
      "perfect-readout-capacity",
      "repeatable-state-update"
    ]
  },
  {
    "title": "Entropy",
    "landmarks": {
      "spectral-entropy": "Eigen entropy",
      "entropy-chain-rule": "Entropy chain rule",
      "relative-entropy-positive": "Relative entropy",
      "shannon-maximum": "Entropy bound",
      "diagonal-entropy": "Diagonal bound"
    },
    "more": [
      "matrix-purification",
      "purification"
    ]
  },
  {
    "title": "Correlations",
    "landmarks": {
      "matrix-strong-subadditivity": "Matrix entropy",
      "equal-trace-entropies": "Equal entropies",
      "mutual-divergence": "Mutual information as divergence",
      "subadditivity": "Entropy and independence",
      "araki-lieb": "Araki–Lieb inequality"
    },
    "more": [
      "strong-subadditivity"
    ]
  },
  {
    "title": "Thermal physics",
    "landmarks": {
      "quantum-free-energy": "Free energy",
      "gibbs-entropy-maximum": "Gibbs readout and stability",
      "free-energy-stability": "Free energy gap",
      "thermal-boson-occupation": "Bose occupation"
    },
    "more": [
      "kms-boundary-condition"
    ]
  },
  {
    "title": "Information",
    "landmarks": {
      "holevo-bound": "The Holevo bound",
      "quantum-pinsker": "Quantum Pinsker inequality",
      "fano-inequality": "Fano’s inequality",
      "relative-entropy-data-processing": "Data processing",
      "memory-rate": "Memory rate"
    },
    "more": [
      "petz-recovery",
      "schumacher-compression"
    ]
  },
  {
    "title": "Entanglement",
    "landmarks": {
      "quantum-broadcasting": "No cloning",
      "no-signalling": "No signal",
      "quantum-error-correction": "Five-qubit code",
      "singlet-chsh-violation": "Optimal CHSH for a noisy singlet",
      "schmidt-majorization": "Nielsen’s theorem"
    },
    "more": [
      "locc-entanglement",
      "classical-chsh",
      "gisin-theorem",
      "quantum-erasure-capacity",
      "tsirelson-bound"
    ]
  },
  {
    "title": "Space and time",
    "landmarks": {
      "minkowski-polarization": "Intervals fix inner products",
      "mass-shell": "The mass shell",
      "lorentz-double-cover": "The spin double cover",
      "joint-momentum-measure": "Joint spectral measure",
      "positive-energy-classification": "Particle classification"
    },
    "more": [
      "massive-little-group"
    ]
  },
  {
    "title": "Energy and mass",
    "landmarks": {
      "repeatability-positivity": "Repeatability and positivity",
      "positive-energy-spectrum": "Forward spectrum",
      "vacuum-energy-floor": "Vacuum energy floor",
      "work-stability": "Stability from work"
    },
    "more": [
      "spectrum-and-mass"
    ]
  },
  {
    "title": "Particles",
    "landmarks": {
      "particle-representation-equivalence": "Mass and spin determine the model",
      "spin-quantization": "Spin and rotations",
      "particle-exchange-classification": "Exchange signs",
      "pauli-exclusion": "Pauli exclusion",
      "general-spin-statistics": "Spin and statistics"
    },
    "more": [
      "particle-irreducibility"
    ]
  },
  {
    "title": "Quantum matter",
    "landmarks": {
      "fock-commutator": "Canonical commutators",
      "free-dirac-evolution": "Free Dirac operator",
      "hydrogen-spectrum": "Bound hydrogen energies",
      "kitaev-supersymmetry-restoration": "Kitaev chain bounds",
      "dirac-clifford": "Clifford relations"
    },
    "more": [
      "electron-shells"
    ]
  },
  {
    "title": "Quantum fields",
    "landmarks": {
      "wightman-reconstruction": "Vacuum reconstruction",
      "vacuum-cyclicity": "Local vacuum cyclicity",
      "time-reflection-positivity": "Reflection positivity",
      "quartic-scalar-field": "Quartic field",
      "quartic-stability": "Quartic stability"
    },
    "more": [
      "detector-covariance"
    ]
  },
  {
    "title": "Maxwell theory",
    "landmarks": {
      "gauge-invariant-strength": "Gauge-invariant field strength",
      "quantized-maxwell-field": "The free quantum Maxwell field",
      "spacelike-commutation": "Spacelike commutation",
      "one-photon-coulomb-law": "The Coulomb potential",
      "photon-field-covariance": "Photon mode covariance"
    },
    "more": [
      "massless-mode-criterion",
      "free-light-mode",
      "two-derivative-electromagnetism"
    ]
  },
  {
    "title": "Scattering",
    "landmarks": {
      "quantum-electrodynamics": "Gauge symmetry of Maxwell-Dirac",
      "ward-takahashi": "Ward-Takahashi",
      "optical-theorem": "Optical theorem",
      "perturbative-wick": "Wick expansion",
      "universal-gravitational-coupling": "Universal coupling"
    },
    "more": [
      "fine-structure-constant",
      "electric-repulsion-gravitational-attraction"
    ]
  },
  {
    "title": "Gauge theory",
    "landmarks": {
      "euler-lagrange-noether": "Noether’s identity",
      "wilson-lattice": "Wilson loops at small scale",
      "yang-mills-equations": "Yang-Mills from the action",
      "wilson-area-expansion": "Wilson area law",
      "stationary-integrals": "Stationarity"
    },
    "more": [
      "hall-conductance"
    ]
  },
  {
    "title": "Electroweak",
    "landmarks": {
      "charge-quantization-from-anomalies": "Charge values from flux",
      "electroweak-masses-and-mixing": "The massless gauge direction",
      "gauge-anomaly-cancellation": "Anomaly cancellation",
      "anomaly-sums": "Anomaly sums"
    },
    "more": [
      "leading-gravity-matter-action"
    ]
  },
  {
    "title": "Curvature",
    "landmarks": {
      "geodesic-motion": "Geodesic motion",
      "levi-civita": "Levi-Civita",
      "bianchi-identities": "First Bianchi",
      "einstein-tensor-conservation": "Einstein tensor conservation"
    },
    "more": [
      "ricci-symmetry"
    ]
  },
  {
    "title": "Gravitation",
    "landmarks": {
      "einstein-equation-from-action": "Local metric variation",
      "physical-wave-polarizations": "Two wave modes",
      "schwarzschild-vacuum": "Schwarzschild metric",
      "planck-energy": "Planck energy in GeV",
      "heavy-sector-response": "Heavy-sector response"
    },
    "more": [
      "collider-response-scale",
      "planck-units"
    ]
  },
  {
    "title": "Horizons",
    "landmarks": {
      "raychaudhuri": "Raychaudhuri’s equation",
      "hawking-temperature": "Hawking temperature",
      "black-hole-area-entropy": "Area entropy",
      "jacobson-einstein-equation": "Einstein from Clausius",
      "light-sheet-entropy-bound": "Radiation on a light sheet"
    },
    "more": [
      "horizon-qubit-scale"
    ]
  },
  {
    "title": "Area bounds",
    "landmarks": {
      "bekenstein-bound": "Bekenstein bound",
      "quantum-area-bound": "A noisy code on a light sheet",
      "trace-decoupling": "Quantum decoupling",
      "ryu-takayanagi": "The replica area formula",
      "boundary-privacy": "Privacy and reconstruction"
    },
    "more": [
      "entropy-to-record-count"
    ]
  },
  {
    "title": "Holography",
    "landmarks": {
      "btz-state-count": "BTZ entropy from modes",
      "brown-henneaux-central-charge": "Central charge",
      "holographic-entropy": "Complementary reconstruction",
      "ads-einstein-equation": "AdS solves Einstein’s equation"
    },
    "more": [
      "holographic-relative-entropy"
    ]
  },
  {
    "title": "Duality",
    "landmarks": {
      "oscillator-unitary": "Matrix and fermion states",
      "bmn-two-loop": "Spin chain and string",
      "euclidean-reconstruction": "Imaginary-time reconstruction",
      "finite-holography": "Finite-rank holography",
      "droplet-reconstruction": "Droplet recovery"
    },
    "more": [
      "vacuum-dictionary"
    ]
  }
];
