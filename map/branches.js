/* Subject navigation only. Open problems have their own visible groups in research.js. */
window.MAP_BRANCHES = [
  { title: "Geometry of a bit",
    landmarks: {
      "ball": "The bit is a ball",
      "three": "A three-dimensional ball",
      "qubit": "The ball is a qubit",
      "two-qubits": "Two-qubit states",
      "quantum-model": "The qubit model"
    },
    more: [
      "given-compact", "given-conditioning", "given-products", "complex-only", "count",
      "classical-bit", "pure-surface", "rotations", "given-weights", "given-turns",
      "pole-turns", "one-sphere", "pole-flip", "link-needs-three", "odds-on-ball",
      "swap-cnot"
    ] },
  { title: "Quantum systems",
    landmarks: {
      "many-bits": "Registers of bits",
      "quantum-theory": "Finite quantum theory",
      "perfect-capacity": "Perfect readout",
      "schrodinger": "Schrödinger’s equation",
      "stone-generator": "Stone’s theorem"
    },
    more: [
      "pair-trace-rule", "pair-group", "given-registers", "state-automorphisms", "matrix-reconstruction",
      "obeys-axioms", "continuous-lift", "universal", "uncertainty", "measured-uncertainty"
    ] },
  { title: "Quantum information",
    landmarks: {
      "projective-measurement": "Projective measurement",
      "bell": "CHSH violation",
      "no-signal": "No signalling",
      "quantum-entropy": "The entropy of quantum states",
      "strong-subadditivity": "Strong subadditivity"
    },
    more: [
      "same-odds", "tsirelson-bound", "noisy-chsh", "locc", "purification",
      "pure-entropy", "subadditivity", "araki-lieb", "conditional-entropy", "gibbs"
    ] },
  { title: "Spacetime and spin",
    landmarks: {
      "frames": "One frame constant",
      "top-speed": "Invariant speed",
      "mass-shell": "Energy and momentum from the free action",
      "spinor-frames": "Two lifts of a spacetime motion",
      "half-steps": "Spin comes in half steps"
    },
    more: [
      "signal-relay", "given-linear", "frame-counterexamples", "rod-calibration", "poincare-cocycle",
      "polarization-shift", "spin-lift", "joint-momentum", "energy-cone"
    ] },
  { title: "Particle families",
    landmarks: {
      "particle": "Massive particles",
      "massless": "Massless helicities",
      "continuous-spin": "Continuous spin",
      "all-particles": "Particle classification",
      "spin-statistics": "Spin and statistics"
    },
    more: [
      "particle-hilbert", "frame-independence", "particle-irreducibility", "particle-labels", "continuous-spin-labels",
      "positive-energy-families", "half-helicity", "exchange", "exclusion", "given-field",
      "every-spin"
    ] },
  { title: "Free fields",
    landmarks: {
      "fock": "Fock space",
      "free-field": "Free lattice field",
      "one-particle": "One quantum above the vacuum",
      "scalar-field": "Charged scalar field",
      "vacuum-normalization": "Scalar vacuum normalization"
    },
    more: [
      "lattice-dynamics", "lattice-dispersion", "klein-gordon", "dirac-packets", "wave-equation",
      "exchange-force", "dirac", "range", "propagators", "occupation-basis"
    ] },
  { title: "Forces and QED",
    landmarks: {
      "soft-factor": "The factor for emitting a soft carrier",
      "charge": "Charge conservation",
      "maxwell": "Maxwell’s equations",
      "qed": "Quantum electrodynamics",
      "hydrogen": "Hydrogen’s energy levels"
    },
    more: [
      "given-vertex", "tree-poles", "scalar-vertex", "radiative-modes", "dirac-soft", "no-spin-three", "given-vector-equation",
      "double-soft", "symmetry-group", "gauge-principle", "compton-tree", "static-exchange",
      "coulomb", "electron-shells", "g-two", "alpha", "push-pull"
    ] },
  { title: "Matter and charge",
    landmarks: {
      "given-cast": "Observed particles and charges",
      "anomaly-traces": "Anomaly traces",
      "charges": "Charge quantization",
      "yukawa": "Allowed Yukawa couplings",
      "formula": "Low-energy action"
    },
    more: [
      "anomalies", "weak-charges", "colour-singlet", "higgs-potential"
    ] },
  { title: "Gravity and actions",
    landmarks: {
      "equivalence": "Universal coupling",
      "weak-einstein": "Weak gravity",
      "curvature": "Curvature: why Einstein’s tensor is conserved",
      "einstein": "Einstein’s equation",
      "lorentz-force": "Lorentz force"
    },
    more: [
      "given-two-derivatives", "given-action", "field-variation", "action-completion", "first-order",
      "waves", "maxwell-curved", "maxwell-action", "planck-units", "massive-response",
      "planck"
    ] },
  { title: "Rays and horizons",
    landmarks: {
      "geodesic-motion": "Geodesic motion",
      "null-pencil": "Local focusing",
      "black-hole-radius": "Schwarzschild radius",
      "black-hole-temperature": "Hawking temperature",
      "quarter-area": "Black-hole entropy"
    },
    more: [
      "screen", "given-rays", "maxwell-rays", "focusing", "given-horizon-fields",
      "warm-horizons", "kms", "boson-mode", "given-local-heat", "jacobson",
      "given-horizon-state", "smallest-length"
    ] },
  { title: "Area bounds",
    landmarks: {
      "entropy-bound": "Light-sheet entropy",
      "sheet-count": "Light-sheet count",
      "area-capacity": "Capture bound",
      "H": "Area-limited information",
      "register-region": "Area bound for a finite register"
    },
    more: [
      "given-entropy-flow", "equal-record", "given-crossing", "given-capture", "given-heat",
      "bits", "saturation", "given-slab", "bekenstein"
    ] },
  { title: "AdS and holography",
    landmarks: {
      "ads": "Anti-de Sitter space in any dimension",
      "btz": "A rotating black hole in AdS₃",
      "boundary-gravity": "Boundary gravity",
      "cardy": "Cardy entropy",
      "area-entanglement": "Entanglement and area"
    },
    more: [
      "ads-scalar", "given-rt", "given-btz", "given-cardy", "hawking-page",
      "given-ads-gravity", "boundary-stress", "central-charge", "ads-killing", "ads-vacuum-energy",
      "ads-rigidity"
    ] },
];
