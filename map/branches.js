/* Reading groups. Only compiled proof terms create dependency arrows. */
window.MAP_BRANCHES = [
  {
    "title": "Linear algebra",
    "landmarks": {
      "hermitian-spectral-theorem": "Eigenbasis",
      "invariant-inner-product": "Haar average",
      "gram-extension": "Matching inner products",
      "hermitian-decomposition": "Matrix split",
      "haar-invariance": "Haar symmetry"
    },
    "more": [
      "hermitian-dimensions",
      "bit-state-ball",
      "matrix-differentiation",
      "differentiate-integrals"
    ]
  },
  {
    "title": "Quantum states",
    "landmarks": {
      "positive-trace-pairing": "Trace pairing",
      "orthogonal-mixture": "Projector sum",
      "positive-differences": "Differences of positive states",
      "multiplicative-power-law": "Power laws",
      "unitary-logarithm": "Unitary log"
    },
    "more": [
      "kraus-positivity",
      "hermitian-exponential",
      "special-unitary-log",
      "partial-trace-spectra",
      "three-dimensional-bit-ball",
      "bloch-ball-qubit"
    ]
  },
  {
    "title": "Operators",
    "landmarks": {
      "orbit-integral": "Orbit integral",
      "dense-generator": "Dense domain",
      "unitary-self-adjoint": "Self-adjoint generator",
      "spectral-continuity": "Spectral continuity",
      "stone-unitary-group": "Stone theorem"
    },
    "more": [
      "robertson-inequality",
      "uncertainty-relation",
      "from-clock-readings"
    ]
  },
  {
    "title": "Canonical motion",
    "landmarks": {
      "schrodinger-regularity": "Weyl continuity",
      "schrodinger-irreducibility": "Weyl irreducibility",
      "stone-von-neumann": "Stone–von Neumann theorem",
      "weyl-propagator": "Canonical quantization",
      "dyson-convergence": "Convergence of driven states"
    },
    "more": [
      "schrodinger-wave-equation",
      "dyson-expansion",
      "adiabatic-evolution",
      "unitary-schrodinger",
      "position-momentum-uncertainty",
      "schrodinger-evolution"
    ]
  },
  {
    "title": "Time and clocks",
    "landmarks": {
      "probability-clock": "Time from probabilities",
      "stationary-clock-test": "When a clock has a Hamiltonian",
      "event-reconstruction": "Plane wave reconstruction",
      "affine-lorentz-transformations": "From worldlines to Poincaré maps",
      "stationary-time-law": "Time shifts"
    },
    "more": [
      "relay-cone",
      "invariant-speed",
      "forward-influence-cone",
      "inertial-frame-action"
    ]
  },
  {
    "title": "Registers",
    "landmarks": {
      "tensor-product-multiplication": "Tensor multiplication",
      "tensor-product-adjoint": "Tensor adjoint",
      "pauli-orthogonality": "Pauli orthogonality",
      "pauli-basis": "Pauli basis",
      "two-qubits": "Two qubits"
    },
    "more": [
      "pair-gate-routing",
      "unitary-controls",
      "shared-qubit-registers",
      "universal-two-qubit-interactions",
      "two-qubit-reversible-group",
      "qubit-register-reconstruction",
      "pair-control-extension",
      "finite-quantum-reconstruction",
      "quantum-reconstruction-model"
    ]
  },
  {
    "title": "Local tests",
    "landmarks": {
      "repeatable-projection": "Repeatable measurement",
      "product-preparation-basis": "Product bases",
      "projective-measurement": "Repeatability and the Lüders rule",
      "quantum-channel-representations": "The channel criterion",
      "lindblad-dynamics": "Lindblad flow"
    },
    "more": [
      "deterministic-reference",
      "channel-distance",
      "fidelity-contraction",
      "perfect-readout-capacity",
      "pair-trace-rule"
    ]
  },
  {
    "title": "Entropy",
    "landmarks": {
      "spectral-entropy": "Eigen entropy",
      "relative-entropy-positive": "Relative entropy",
      "shannon-maximum": "Entropy bound",
      "klein-inequality": "Klein bound",
      "diagonal-entropy": "Diagonal bound"
    },
    "more": [
      "matrix-purification",
      "classical-subadditivity",
      "entropy-chain-rule",
      "gibbs-entropy-maximum"
    ]
  },
  {
    "title": "Correlations",
    "landmarks": {
      "matrix-subadditivity": "Trace entropy",
      "matrix-entropy-triangle": "Entropy gap",
      "mutual-divergence": "Mutual information as divergence",
      "product-relative-entropy": "Product divergence",
      "matrix-strong-subadditivity": "Matrix entropy"
    },
    "more": [
      "equal-trace-entropies",
      "quantum-free-energy",
      "boltzmann-entropy-production",
      "strong-subadditivity"
    ]
  },
  {
    "title": "Information",
    "landmarks": {
      "holevo-bound": "The Holevo bound",
      "quantum-pinsker": "Quantum Pinsker inequality",
      "schumacher-compression": "Source coding",
      "fano-inequality": "Fano’s inequality",
      "entropy-continuity": "Entropy continuity"
    },
    "more": [
      "relative-entropy-data-processing",
      "petz-recovery",
      "entropic-uncertainty"
    ]
  },
  {
    "title": "Entanglement",
    "landmarks": {
      "quantum-broadcasting": "No cloning",
      "locc-entanglement": "Cannot entangle",
      "no-signalling": "No signal",
      "quantum-error-correction": "Five-qubit code",
      "classical-chsh": "Classical CHSH bound"
    },
    "more": [
      "singlet-chsh-violation",
      "gisin-theorem",
      "schmidt-majorization",
      "quantum-erasure-capacity",
      "tsirelson-bound"
    ]
  },
  {
    "title": "Space and time",
    "landmarks": {
      "massive-little-group": "The massive little group",
      "minkowski-polarization": "Intervals fix inner products",
      "lorentz-double-cover": "The spin double cover",
      "joint-momentum-measure": "Joint spectral measure",
      "mass-shell": "The mass shell"
    },
    "more": [
      "inertial-frame-transformations",
      "mass-central-charge",
      "projective-poincare-lift",
      "repeatability-positivity",
      "positive-energy-spectrum",
      "positive-energy-classification"
    ]
  },
  {
    "title": "Particles",
    "landmarks": {
      "particle-representation-equivalence": "Mass and spin determine the model",
      "spin-quantization": "Spin and rotations",
      "half-integer-helicity": "Helicity labels",
      "particle-exchange-classification": "Exchange signs",
      "free-spin-statistics": "Spinor exchange at spacelike points"
    },
    "more": [
      "particle-irreducibility",
      "pauli-exclusion",
      "positive-energy-families",
      "general-spin-statistics"
    ]
  },
  {
    "title": "Fock space",
    "landmarks": {
      "fock-commutator": "Canonical commutators",
      "fock-occupation-basis": "Occupation vectors",
      "fock-schrodinger": "Many-particle Schrödinger law",
      "lattice-dynamics": "Lattice evolution",
      "fermi-gas-limits": "Cold Fermi gas"
    },
    "more": [
      "kitaev-supersymmetry-restoration"
    ]
  },
  {
    "title": "Quantum fields",
    "landmarks": {
      "wightman-reconstruction": "Vacuum reconstruction",
      "vacuum-cyclicity": "Local vacuum cyclicity",
      "klein-gordon-packets": "Klein-Gordon wave packets",
      "positive-kernel-exponential": "Kernel exp",
      "scalar-vacuum-correlator": "Scalar vacuum correlator"
    },
    "more": [
      "scalar-wedge-vacuum",
      "free-lattice-field",
      "detector-covariance"
    ]
  },
  {
    "title": "Scalar field",
    "landmarks": {
      "quartic-stability": "Quartic stability",
      "time-reflection-positivity": "Reflection positivity",
      "time-generator": "Hamiltonian graphs",
      "timelike-mass-gap": "Timelike gap",
      "scalar-mass-shell": "Mass shell bound"
    },
    "more": [
      "connected-four-point",
      "vacuum-clustering",
      "boost-ward-identity",
      "quartic-scalar-field"
    ]
  },
  {
    "title": "Dirac theory",
    "landmarks": {
      "dirac-clifford": "Clifford relations",
      "free-dirac-evolution": "Free Dirac operator",
      "electron-g-factor": "Dirac g factor",
      "electron-shells": "Shell capacity",
      "hydrogen-spectrum": "Bound hydrogen energies"
    },
    "more": [
      "dirac-mass-shell",
      "dirac-cauchy-flux",
      "electromagnetic-form-factors"
    ]
  },
  {
    "title": "Maxwell theory",
    "landmarks": {
      "gauge-invariant-strength": "Gauge-invariant field strength",
      "flat-spacetime-maxwell": "Selecting the Maxwell operator",
      "curved-spacetime-maxwell": "Maxwell on curved space",
      "maxwell-action": "Maxwell stress from the action",
      "retarded-maxwell": "Retarded fields"
    },
    "more": [
      "maxwell-geometric-optics",
      "light-ray-geodesics"
    ]
  },
  {
    "title": "Photons",
    "landmarks": {
      "quantized-maxwell-field": "The free quantum Maxwell field",
      "spacelike-commutation": "Spacelike commutation",
      "massless-mode-criterion": "Static and massless modes",
      "one-photon-coulomb-law": "The Coulomb potential",
      "photon-packet-construction": "Both helicities"
    },
    "more": [
      "quantum-maxwell-equation",
      "photon-clustering",
      "free-light-mode"
    ]
  },
  {
    "title": "Photon spectra",
    "landmarks": {
      "photon-vacuum-ray": "A unique vacuum ray",
      "photon-spectrum-band": "One photon versus two",
      "photon-spectrum": "The full forward light cone",
      "photon-positive-energy": "Positive energy for every observer"
    },
    "more": [
      "photon-hamiltonian"
    ]
  },
  {
    "title": "QED",
    "landmarks": {
      "quantum-electrodynamics": "Gauge symmetry of Maxwell-Dirac",
      "ward-takahashi": "Ward-Takahashi",
      "optical-theorem": "Optical theorem",
      "perturbative-wick": "Wick expansion",
      "klein-nishina": "Klein-Nishina law"
    },
    "more": [
      "maxwell-static-exchange",
      "yukawa-range",
      "qed-renormalization",
      "fine-structure-constant",
      "electric-repulsion-gravitational-attraction"
    ]
  },
  {
    "title": "Scattering",
    "landmarks": {
      "charge-conservation": "Soft gauge shifts and charge",
      "universal-gravitational-coupling": "Universal coupling",
      "soft-emission-factor": "Soft emission",
      "dirac-soft-photon-emission": "Dirac photon residue"
    },
    "more": [
      "charge-lie-algebra"
    ]
  },
  {
    "title": "Variations",
    "landmarks": {
      "euler-lagrange-noether": "Noether’s identity",
      "stationary-integrals": "Stationarity",
      "first-variation": "Variation",
      "phase-charge": "Phase generator",
      "local-phase-invariance": "Local phase invariance"
    },
    "more": [
      "geodesic-motion",
      "lorentz-force"
    ]
  },
  {
    "title": "Gauge theory",
    "landmarks": {
      "hall-conductance": "Hall conductance",
      "wilson-lattice": "Wilson loops at small scale",
      "yang-mills-equations": "Yang-Mills from the action",
      "flux-quantization": "Flux quantization",
      "brst-identity": "BRST nilpotence"
    },
    "more": [
      "wilson-area-expansion",
      "gauge-vertices"
    ]
  },
  {
    "title": "Electroweak",
    "landmarks": {
      "charge-quantization-from-anomalies": "Charge values from flux",
      "anomaly-traces": "Anomaly traces",
      "higgs-potential": "The quartic Higgs potential",
      "electroweak-masses-and-mixing": "The massless gauge direction",
      "weak-doublet-charges": "Weak multiplet charges"
    },
    "more": [
      "chiral-measure-invariance",
      "neutral-yukawa-couplings",
      "gauge-anomaly-cancellation"
    ]
  },
  {
    "title": "Curvature",
    "landmarks": {
      "levi-civita": "Levi-Civita",
      "bianchi-identities": "First Bianchi",
      "contracted-bianchi": "Contraction",
      "einstein-tensor-conservation": "Einstein tensor conservation",
      "curvature-bianchi": "Cyclic sum"
    },
    "more": [
      "einstein-from-ricci",
      "ricci-symmetry"
    ]
  },
  {
    "title": "Gravitation",
    "landmarks": {
      "natural-gravity-tensors": "Natural gravity tensors",
      "einstein-equation-from-action": "Local metric variation",
      "gravitational-boundary-action": "Boundary action",
      "physical-wave-polarizations": "Two wave modes",
      "einstein-initial-data": "Einstein constraints"
    },
    "more": [
      "planck-energy",
      "adm-mass",
      "einstein-tensor-linearization",
      "linearized-einstein-equation",
      "collider-response-scale",
      "planck-units"
    ]
  },
  {
    "title": "Black holes",
    "landmarks": {
      "spherical-vacuum": "Spherical vacuum geometry",
      "schwarzschild-vacuum": "Schwarzschild metric",
      "schwarzschild-radius": "Trapped directions",
      "schwarzschild-photon-sphere": "Photon sphere",
      "light-bending": "Light bending"
    },
    "more": [
      "schwarzschild-orbits",
      "perihelion-advance"
    ]
  },
  {
    "title": "Horizons",
    "landmarks": {
      "raychaudhuri": "Raychaudhuri’s equation",
      "hawking-temperature": "Hawking temperature",
      "black-hole-area-entropy": "Area entropy",
      "jacobson-einstein-equation": "Einstein from Clausius",
      "horizon-temperature": "Unruh temperature"
    },
    "more": [
      "stationary-horizon-geometry",
      "temperature-period",
      "null-geodesic-focusing",
      "kms-boundary-condition",
      "horizon-qubit-scale"
    ]
  },
  {
    "title": "Null surfaces",
    "landmarks": {
      "light-sheet-entropy-bound": "Radiation on a light sheet",
      "null-geodesic-deviation": "Null ray deviation",
      "bekenstein-bound": "Bekenstein bound",
      "diagonal-null-energy": "Diagonal QNEC",
      "stationary-null-focusing": "Null focusing"
    },
    "more": [
      "null-generator",
      "scalar-null-entropy",
      "null-slab-entropy"
    ]
  },
  {
    "title": "Area bounds",
    "landmarks": {
      "quantum-area-bound": "A noisy code on a light sheet",
      "trace-decoupling": "Quantum decoupling",
      "ryu-takayanagi": "The replica area formula",
      "boundary-privacy": "Privacy and reconstruction",
      "holographic-entropy": "Complementary reconstruction"
    },
    "more": [
      "entropy-to-record-count",
      "one-bit-area",
      "imperfect-decoding-entropy"
    ]
  },
  {
    "title": "Anti-de Sitter",
    "landmarks": {
      "anti-de-sitter-metric": "The AdS connection",
      "ads-einstein-equation": "AdS solves Einstein’s equation",
      "ads-scalar-modes": "AdS scalar threshold",
      "btz-state-count": "BTZ entropy from modes",
      "rotating-btz-black-hole": "Rotating BTZ"
    },
    "more": [
      "brown-henneaux-central-charge",
      "cardy-btz-entropy",
      "hawking-page-transition"
    ]
  },
  {
    "title": "Holography",
    "landmarks": {
      "holographic-relative-entropy": "Two-sided recovery",
      "edge-dimension": "Edge dimension",
      "ads-interval-entropy": "AdS interval entropy",
      "thermofield-mirror": "Thermal mirror",
      "finite-recovery-tests": "A finite test for recovery"
    },
    "more": [
      "vacuum-dictionary",
      "cyclic-dictionary"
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
      "closed-field-reconstruction",
      "analytic-dictionary",
      "dense-field-dictionary"
    ]
  }
];
