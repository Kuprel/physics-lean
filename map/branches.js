/* Reading groups. Only compiled proof terms create dependency arrows. */
window.MAP_BRANCHES = [
  {
    "title": "Symmetry and operators",
    "landmarks": {
      "hermitian-spectral-theorem": "Spectral theorem",
      "invariant-inner-product": "Invariant inner product",
      "gram-extension": "Gram isometry",
      "orthogonal-mixture": "Spectral mixture",
      "stone-von-neumann": "Stone–von Neumann theorem"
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
      "dyson-convergence": "Dyson series limits",
      "schrodinger-wave-equation": "Schrödinger evolution",
      "weyl-propagator": "Canonical quantization"
    },
    "more": [
      "lindblad-dynamics",
      "from-clock-readings",
      "schrodinger-evolution",
      "adiabatic-evolution",
      "unitary-schrodinger"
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
      "quantum-reconstruction-model"
    ]
  },
  {
    "title": "Registers and control",
    "landmarks": {
      "deterministic-reference": "State separation",
      "pair-gate-routing": "Routing two-bit gates",
      "unitary-controls": "Unitary control",
      "shared-qubit-registers": "Register control"
    },
    "more": [
      "qubit-register-reconstruction",
      "universal-two-qubit-interactions",
      "two-qubit-reversible-group"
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
      "pair-control-extension",
      "position-momentum-uncertainty"
    ]
  },
  {
    "title": "Quantum correlations",
    "landmarks": {
      "classical-chsh": "Classical CHSH bound",
      "singlet-chsh-violation": "Singlet correlations",
      "no-signalling": "No signalling",
      "tsirelson-bound": "Tsirelson bound",
      "gisin-theorem": "Gisin’s theorem"
    },
    "more": [
      "locc-entanglement",
      "quantum-broadcasting",
      "schmidt-majorization",
      "werner-pair-separability"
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
      "strong-subadditivity",
      "gibbs-entropy-maximum",
      "boltzmann-entropy-production"
    ]
  },
  {
    "title": "Information inequalities",
    "landmarks": {
      "fano-inequality": "Fano’s inequality",
      "entropy-continuity": "Entropy continuity",
      "relative-entropy-data-processing": "Data processing",
      "entropic-uncertainty": "Entropic uncertainty",
      "pure-zhang-yeung": "Pure Zhang-Yeung"
    },
    "more": [
      "fidelity-contraction"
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
      "quantum-pinsker",
      "petz-recovery",
      "quantum-erasure-capacity"
    ]
  },
  {
    "title": "Space and time",
    "landmarks": {
      "affine-lorentz-transformations": "Lorentz geometry",
      "minkowski-polarization": "Minkowski form",
      "mass-shell": "Energy and momentum",
      "lorentz-double-cover": "Spin double cover"
    },
    "more": [
      "forward-influence-cone",
      "inertial-frame-action",
      "positive-energy-spectrum",
      "repeatability-positivity",
      "projective-poincare-lift"
    ]
  },
  {
    "title": "Clocks and geometry",
    "landmarks": {
      "probability-clock": "Time from probabilities",
      "event-reconstruction": "Plane wave reconstruction",
      "orbit-metric": "Geometry from orbits",
      "quantum-clock-feedback": "Quantum clock feedback"
    },
    "more": [
      "crossing-stress"
    ]
  },
  {
    "title": "Particles and spin",
    "landmarks": {
      "spin-quantization": "Spin quantization",
      "pauli-exclusion": "Pauli exclusion",
      "free-spin-statistics": "Spinor exchange",
      "positive-energy-classification": "Particle classification",
      "kitaev-supersymmetry-restoration": "Kitaev chain bounds"
    },
    "more": [
      "joint-momentum-measure",
      "particle-representation-equivalence",
      "general-spin-statistics",
      "massive-little-group",
      "half-integer-helicity",
      "particle-exchange-classification"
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
      "detector-covariance",
      "fock-occupation-basis"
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
      "fine-structure-constant",
      "retarded-maxwell",
      "flux-quantization"
    ]
  },
  {
    "title": "Electrons and scattering",
    "landmarks": {
      "free-dirac-evolution": "Free Dirac operator",
      "electron-shells": "Shell capacity",
      "electron-g-factor": "Dirac g factor",
      "optical-theorem": "Optical theorem",
      "klein-nishina": "Klein-Nishina law"
    },
    "more": [
      "perturbative-wick"
    ]
  },
  {
    "title": "Symmetries and forces",
    "landmarks": {
      "charge-conservation": "Charge conservation",
      "ward-takahashi": "Ward–Takahashi identity",
      "yang-mills-equations": "Yang–Mills equations",
      "hall-conductance": "Hall conductance"
    },
    "more": [
      "wilson-lattice",
      "brst-identity",
      "wilson-area-expansion"
    ]
  },
  {
    "title": "Electroweak theory",
    "landmarks": {
      "higgs-potential": "Higgs potential",
      "electroweak-masses-and-mixing": "Electroweak mixing",
      "anomaly-traces": "Anomaly cancellation",
      "charge-quantization-from-anomalies": "Charge quantization"
    },
    "more": [
      "gauge-anomaly-cancellation"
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
      "collider-response-scale",
      "gravitational-boundary-action",
      "physical-wave-polarizations"
    ]
  },
  {
    "title": "Schwarzschild geometry",
    "landmarks": {
      "schwarzschild-vacuum": "Schwarzschild metric",
      "schwarzschild-radius": "Trapped directions",
      "schwarzschild-photon-sphere": "Photon sphere",
      "light-bending": "Light bending"
    },
    "more": [
      "perihelion-advance"
    ]
  },
  {
    "title": "Horizons",
    "landmarks": {
      "raychaudhuri": "Raychaudhuri equation",
      "hawking-temperature": "Hawking temperature",
      "black-hole-area-entropy": "Area entropy",
      "btz-state-count": "BTZ state count"
    },
    "more": [
      "jacobson-einstein-equation",
      "horizon-temperature",
      "kms-boundary-condition"
    ]
  },
  {
    "title": "Null rays and entropy",
    "landmarks": {
      "light-ray-geodesics": "Geometric optics",
      "null-geodesic-deviation": "Null ray deviation",
      "bekenstein-bound": "Bekenstein bound",
      "diagonal-null-energy": "Diagonal QNEC"
    },
    "more": [
      "stationary-null-focusing"
    ]
  },
  {
    "title": "Information and geometry",
    "landmarks": {
      "light-sheet-entropy-bound": "Light sheet entropy",
      "entropy-to-record-count": "Record count",
      "quantum-area-bound": "Quantum decoding",
      "trace-decoupling": "Trace decoupling"
    },
    "more": [
      "horizon-qubit-scale"
    ]
  },
  {
    "title": "Holography and duality",
    "landmarks": {
      "ryu-takayanagi": "Replica area formula",
      "boundary-privacy": "Reconstruction and privacy",
      "holographic-entropy": "Holographic entropy",
      "vacuum-dictionary": "Vacuum correlations",
      "finite-holography": "Finite-rank holography"
    },
    "more": [
      "oscillator-unitary",
      "bmn-two-loop",
      "euclidean-reconstruction"
    ]
  },
  {
    "title": "AdS and reconstruction",
    "landmarks": {
      "rotating-btz-black-hole": "Rotating BTZ",
      "brown-henneaux-central-charge": "Central charge",
      "holographic-relative-entropy": "Two-sided recovery",
      "droplet-reconstruction": "Droplet recovery"
    },
    "more": [
      "edge-dimension"
    ]
  }
];
