/* Reading groups. Only compiled proof terms create dependency arrows. */
window.MAP_BRANCHES = [
  {
    "title": "Linear algebra",
    "landmarks": {
      "hermitian-spectral-theorem": "Eigenbasis",
      "total-family-span": "Total families",
      "gram-extension": "Matching inner products",
      "invariant-inner-product": "Haar average",
      "hermitian-decomposition": "Matrix split"
    },
    "more": [
      "bit-state-ball",
      "determinant-recovery"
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
      "dense-generator": "Dense domain",
      "uncertainty-relation": "Uncer­tainty",
      "spectral-continuity": "Spectral continuity"
    },
    "more": [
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
      "stationary-clock-test": "Clock Hamiltonians",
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
      "finite-quantum-reconstruction": "Finite quantum reconstruction"
    },
    "more": [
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
      "matrix-purification": "Rank-one lift"
    },
    "more": [
      "purification"
    ]
  },
  {
    "title": "Correlations",
    "landmarks": {
      "matrix-subadditivity": "Entropy subadditivity",
      "matrix-strong-subadditivity": "Matrix entropy",
      "equal-trace-entropies": "Equal entropies",
      "mutual-divergence": "Mutual information as divergence",
      "subadditivity": "Entropy and independence"
    },
    "more": [
      "araki-lieb",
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
      "hawking-temperature"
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
      "quantum-broadcasting": "Broadcasting criterion",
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
      "pauli-exclusion": "Pauli exclusion"
    },
    "more": [
      "general-spin-statistics"
    ]
  },
  {
    "title": "Quantum matter",
    "landmarks": {
      "fock-commutator": "Canonical commutators",
      "free-dirac-evolution": "Free Dirac operator",
      "hydrogen-spectrum": "Bound hydrogen energies",
      "kitaev-supersymmetry-restoration": "Kitaev chain bounds"
    },
    "more": [
      "dirac-clifford"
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
      "light-ray-geodesics": "Geometric optics",
      "spacelike-commutation": "Spacelike commutation",
      "one-photon-coulomb-law": "The Coulomb potential"
    },
    "more": [
      "photon-field-covariance",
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
      "fine-structure-constant"
    ]
  },
  {
    "title": "Gauge theory",
    "landmarks": {
      "euler-lagrange-noether": "Noether’s identity",
      "wilson-lattice": "Wilson loops at small scale",
      "yang-mills-equations": "Yang-Mills from the action",
      "su2-circle-fermion": "SU(2) on a circle",
      "torus-cover-expansion": "Connected torus covers"
    },
    "more": [
      "wilson-area-expansion",
      "hall-conductance"
    ]
  },
  {
    "title": "Charge and mass",
    "landmarks": {
      "charge-quantization-from-anomalies": "Charge values from flux",
      "gauge-anomaly-cancellation": "Anomaly cancellation",
      "electric-repulsion-gravitational-attraction": "Electric and gravitational scales",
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
      "natural-gravity-tensors": "Lovelock’s theorem"
    },
    "more": [
      "einstein-tensor-conservation"
    ]
  },
  {
    "title": "Gravitation",
    "landmarks": {
      "einstein-equation-from-action": "Local metric variation",
      "physical-wave-polarizations": "Two wave modes",
      "schwarzschild-vacuum": "Schwarzschild metric",
      "orbit-metric": "Metric from orbiting clocks",
      "jacobi-clock-bound": "Jacobi clock bound"
    },
    "more": [
      "moving-clock-density",
      "three-constant-recovery",
      "planck-energy",
      "heavy-sector-response",
      "collider-response-scale",
      "planck-units"
    ]
  },
  {
    "title": "Horizons",
    "landmarks": {
      "raychaudhuri": "Raychaudhuri’s equation",
      "light-sheet-entropy-bound": "Radiation on a light sheet",
      "black-hole-area-entropy": "Area entropy",
      "jacobson-einstein-equation": "Einstein from Clausius"
    },
    "more": [
      "horizon-qubit-scale"
    ]
  },
  {
    "title": "Area bounds",
    "landmarks": {
      "bekenstein-bound": "Bekenstein bound",
      "stationary-null-focusing": "Null focusing",
      "boundary-privacy": "Privacy and reconstruction",
      "entropy-to-record-count": "Decoding with errors"
    },
    "more": [
      "holographic-entropy"
    ]
  },
  {
    "title": "Holography",
    "landmarks": {
      "btz-state-count": "BTZ entropy from modes",
      "finite-holography": "Finite-rank holography",
      "vacuum-dictionary": "Matching vacuum responses",
      "ads-slice-geometry": "AdS slice geometry"
    },
    "more": [
      "singlet-four-point"
    ]
  },
  {
    "title": "Droplet measurements",
    "landmarks": {
      "moment-ratio-order": "Moment ratios",
      "squared-ratio-remainder": "Squared ratio bound",
      "droplet-moment-threshold": "Moment fits",
      "finite-height-resolution": "Probe height"
    },
    "more": [
      "droplet-reconstruction"
    ]
  },
  {
    "title": "Scalar probes",
    "landmarks": {
      "fitted-signal-order": "Order of fitted signals",
      "fractional-negative-type": "Strict negative type",
      "return-table-rigidity": "Return table rigidity",
      "scalar-resolution": "Scalar resolution"
    },
    "more": [
      "three-return-clock",
      "six-state-geometry"
    ]
  },
  {
    "title": "Duality",
    "landmarks": {
      "oscillator-unitary": "Matrix and fermion states",
      "scalar-cylinder-unitary": "Scalar correspondence",
      "bmn-two-loop": "Spin chain and string",
      "euclidean-reconstruction": "Imaginary-time reconstruction"
    },
    "more": [
      "balanced-permutations"
    ]
  }
];
