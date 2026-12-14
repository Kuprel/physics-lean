/* Proof map data, part 4 of 4: quantum fields, quantum electrodynamics, holography, and more
   open questions. The cited boxes here have Lean proofs in progress: see TODO.md. */
window.MAP_NODES = (window.MAP_NODES || []).concat((function () {
  const R = String.raw;
  return [
    { id: 'fock', k: 'ci', c: 8.6, r: 12, l: 'Adding and removing|identical particles', t: 'Adding and removing identical particles', s: 'Step 8',
      x: R`States with any number of identical particles form one system. One operation adds a particle and another removes one, and the two obey the rule below. For the other exchange sign, adding the same particle twice gives zero, which is the exclusion principle (Fock 1932). Standard. A Lean proof is in progress and is not finished.`,
      eq: R`a_i\,a_j^{\dagger}-a_j^{\dagger}\,a_i=\delta_{ij}`,
      d: ['exchange', 'exclusion'] },

    { id: 'free-field', k: 'ci', c: 8.8, r: 13, l: 'A free field,|built exactly', t: 'A free field, built exactly', s: 'Step 8',
      x: R`Put one oscillator at each point of a grid and tie each to its neighbors. The field then obeys the wave equation below and splits into independent modes. Each mode holds a whole number of quanta, and on a fine grid a quantum has \(E^2=p^2+m^2\). So the particles above are the ripples of a field. Standard. A Lean proof is in progress and is not finished.`,
      eq: R`\ddot\phi=\nabla^{2}\phi-m^{2}\phi,\qquad H=\sum_k\omega_k\big(a_k^{\dagger}a_k+\tfrac12\big)`,
      d: ['fock', 'schrodinger', 'particle'] },

    { id: 'wave-equation', k: 'ci', c: 8.2, r: 14, l: 'A slow particle|obeys Schrödinger’s|wave equation', t: 'A slow particle obeys Schrödinger’s wave equation', s: 'Step 8',
      x: R`For a slow quantum, \(E=\sqrt{m^2+p^2}\) is the rest energy plus \(p^2/2m\), and a wave with that energy obeys the equation below. This would fix the \(H\) of a free particle, which the Schrödinger box leaves open. Standard. Not yet checked here.`,
      eq: R`i\,\partial_t\psi=-\frac{1}{2m}\,\nabla^{2}\psi`,
      d: ['free-field', 'schrodinger'] },

    { id: 'exchange-force', k: 'ci', c: 5.5, r: 14, l: 'Forces come from|exchanged quanta', t: 'Forces come from exchanged quanta', s: 'Step 9',
      x: R`Two sources held fixed in a free field lower its energy by an amount that depends on both. For a spin-0 field, like sources attract. Standard. Not yet checked here.`,
      eq: R`E=E_{0}-\tfrac12\,J^{T}K^{-1}J`,
      d: ['free-field'] },

    { id: 'dirac', k: 'ci', c: 6.2, r: 12, l: 'Dirac’s equation|is forced', t: 'Dirac’s equation is forced', s: 'Step 8',
      x: R`An equation with one derivative whose square is \(E^2=p^2+m^2\) needs coefficients that obey the rule below. Plain numbers cannot, and four-by-four matrices can. Its four components are two spin states of a particle and two of its antiparticle (Dirac 1928). Not yet checked here.`,
      eq: R`\gamma^{\mu}\gamma^{\nu}+\gamma^{\nu}\gamma^{\mu}=2\,\eta^{\mu\nu}`,
      d: ['particle', 'half-steps'] },

    { id: 'gauge-principle', k: 'ci', c: 2.8, r: 15, l: 'A local phase|needs a field', t: 'A phase that varies from place to place needs a field', s: 'Step 9',
      x: R`Let the phase of a state vary from place to place. The plain derivative then fails, and adding a field \(A_\mu\) to it repairs this. Two such derivatives fail to commute by the field strength of Maxwell's equations (Weyl 1929). Not yet checked here.`,
      eq: R`D_\mu=\partial_\mu-ieA_\mu,\qquad D_\mu D_\nu-D_\nu D_\mu=-ie\,F_{\mu\nu}`,
      d: ['maxwell'] },

    { id: 'qed', k: 'ci', c: 3.4, r: 16, l: 'QED: light and|charged matter|fit together', t: 'Quantum electrodynamics: light and charged matter fit together', s: 'Step 9',
      x: R`Dirac's equation coupled to Maxwell's through \(D_\mu\). The electron's current is conserved, as Maxwell's equations demand of any source, and two charges at rest are left with Coulomb's law. Loops add corrections that match experiment to better than one part in a billion. All of this is cited. A Lean proof of the equations and of the lowest-order amplitudes is in progress and is not finished.`,
      eq: R`\big(\gamma^{\mu}D_{\mu}+m\big)\psi=0,\qquad \partial_{\mu}F^{\mu\nu}=e\,\bar\psi\gamma^{\nu}\psi`,
      d: ['dirac', 'gauge-principle', 'maxwell', 'given-cast~'] },

    { id: 'g-two', k: 'ci', c: 5.0, r: 16, l: 'The electron’s|magnet: g = 2', t: 'The electron’s magnet: g = 2', s: 'Step 9',
      x: R`Squaring Dirac's equation in a magnetic field shows the spin counted twice next to motion in a circle, so \(g=2\) (Dirac 1928). Experiment finds 2.0023, and the excess comes from loops (Schwinger 1948). Not yet checked here.`,
      eq: R`(\gamma\cdot D)^{2}=D^{2}+eB\,(L_z+2S_z)+\dots`,
      d: ['dirac', 'gauge-principle'] },

    { id: 'alpha', k: 'ci', c: 3.4, r: 17, l: 'The strength of QED|is a pure number', t: 'The strength of QED is a pure number', s: 'Step 10',
      x: R`From the charge of the electron, \(\hbar\), \(c\) and \(\varepsilon_0\) there is one combination without units. Its measured value is close to 1/137. Nothing in the axioms fixes it. Not yet checked here.`,
      eq: R`\alpha=\frac{e^{2}}{4\pi\varepsilon_{0}\hbar c}\approx\frac{1}{137.036}`,
      d: ['qed'] },

    { id: 'given-entropy-flow', k: 'as', c: 14.0, r: 16, l: 'Entropy flows|locally, and energy|pays for it', t: 'Entropy flows locally, and energy pays for it', s: 'Assumed at the edge',
      x: R`Two conditions on matter. Entropy can be described by a local flow, and along a light ray that flow grows no faster than \(2\pi/\hbar\) times the energy crossing the ray. Where a sheet of light starts, the flow is no more than the sheet's rate of shrinking allows. They are argued to hold for ordinary matter. They are not derived from the axioms.`,
      d: [] },

    { id: 'entropy-bound', k: 'ci', c: 13.0, r: 17, l: 'Einstein’s equation|gives the area limit', t: 'For ordinary matter, Einstein’s equation gives the area limit', s: 'The edge',
      x: R`Shine light inward from a surface. The entropy passing through that sheet of light is at most a quarter of the area the sheet loses, in Planck units, if matter meets the two conditions (Flanagan, Marolf and Wald 2000; Bousso, Flanagan and Marolf 2003). So for such matter the limit that H states follows from Einstein's equation. Another box runs the other way, from the area law to Einstein's equation. Cited. A Lean proof is in progress and is not finished.`,
      eq: R`S\ \le\ \frac{A_{0}-A_{1}}{4\,\ell_P^{2}}`,
      d: ['focusing', 'einstein', 'given-entropy-flow'] },

    { id: 'ads', k: 'ci', c: 15.0, r: 15, l: 'Anti-de Sitter|space, an exact|solution', t: 'Anti-de Sitter space is an exact solution', s: 'The edge',
      x: R`Einstein's equation with a negative cosmological constant has a solution with the same curvature everywhere: anti-de Sitter space. It has a boundary at infinity, and it is the setting where the holographic idea can be tested in detail. Standard. Not yet checked here.`,
      eq: R`ds^{2}=\frac{L^{2}}{z^{2}}\big(dz^{2}-dt^{2}+dx^{2}\big),\qquad R_{\mu\nu}=-\frac{2}{L^{2}}\,g_{\mu\nu}`,
      d: ['curvature'] },

    { id: 'area-entanglement', k: 'ci', c: 15.4, r: 16, l: 'Area as|entanglement: the|simplest case', t: 'Area as entanglement: the simplest case', s: 'The edge',
      x: R`Take an interval on the boundary of anti-de Sitter space. The shortest curve through the inside that ends on it is a half circle. The area law of H applied to that curve gives the entanglement entropy that a field theory on the boundary is known to have (Ryu and Takayanagi 2006). Cited. Not yet checked here.`,
      eq: R`S=\frac{\text{length}}{4G}=\frac{c}{3}\,\log\frac{\ell}{\epsilon}`,
      d: ['ads', 'H~'] },

    { id: 'holographic-theory', k: 'op', c: 14.6, r: 19, l: 'A holographic theory|of gravity', t: 'A holographic theory of gravity', s: 'Open',
      x: R`Maldacena's conjecture (1997): quantum gravity in anti-de Sitter space is exactly a quantum field theory without gravity that lives on the boundary. If true, it is a complete quantum theory of gravity for such a space, and H holds in it. It has passed many tests. It is not proved.`,
      d: ['area-entanglement', 'entropy-bound'] },

    { id: 'interacting-fields', k: 'op', c: 8.2, r: 20, l: 'Interacting fields,|built exactly', t: 'Interacting fields, built exactly', s: 'Open',
      x: R`With interactions, physicists compute by adding corrections order by order, and the results match experiment to better than one part in a billion. But no one has built an interacting quantum field theory in four dimensions as a mathematical object. For the strong force this is one of the Clay millennium problems. QED on its own is widely expected not to exist at arbitrarily high energy. Until such an object exists, the join from the axioms to the full formula cannot be checked by machine.`,
      d: ['qed', 'free-field'] },

    { id: 'information-paradox', k: 'op', c: 10.2, r: 20, l: 'Does information|escape a black hole?', t: 'Does information escape a black hole?', s: 'Open',
      x: R`A black hole is warm, so it radiates and shrinks. If the radiation were exactly thermal, a black hole that evaporates would turn a pure state into a mixed one. That is against A4, which says change can be undone. Calculations since 2019 show how the entropy of the radiation can come back down, as reversible change requires. How the information gets out in a universe like ours is not settled.`,
      d: ['black-hole-temperature', 'quarter-area'] },

    { id: 'our-universe', k: 'op', c: 15.6, r: 20, l: 'Holography for a|universe like ours', t: 'Holography for a universe like ours', s: 'Open',
      x: R`Our universe expands faster and faster, so it has a horizon of its own, and by H that horizon holds about \(10^{122}\) bits. The best understood holographic theory needs the opposite curvature and a boundary at infinity. No one knows what the holographic description of an expanding universe is, or where it would live.`,
      d: ['holographic-theory', 'bits'] },

    { id: 'vacuum-energy', k: 'op', c: 6.1, r: 20, l: 'Why empty space|weighs so little', t: 'Why empty space weighs so little', s: 'Open',
      x: R`Each mode of a field keeps an energy of \(\tfrac12\hbar\omega\) even when it is empty. Summed up to the Planck scale, that energy would curve space about \(10^{120}\) times more strongly than the measured cosmological constant does. Nothing in the axioms explains why the sum is so nearly zero and yet not zero.`,
      d: ['free-field', 'einstein'] },

    { id: 'dark-sector', k: 'op', c: 2.2, r: 20, l: 'Dark matter, and the|missing antimatter', t: 'Dark matter, and the missing antimatter', s: 'Open',
      x: R`Galaxies and the early universe show about five times more matter than the known cast can supply. And the universe is made of matter with almost no antimatter, though the formula treats the two nearly alike. Neither fact is explained by anything on the map.`,
      d: ['formula'] },

    { id: 'measurement', k: 'op', c: 0.4, r: 20, l: 'What a|measurement is', t: 'What a measurement is', s: 'Open',
      x: R`The setting takes measurements and their outcomes as given, and the axioms say how the odds behave. They do not say which physical processes count as measurements, or why one outcome happens and not another. Decoherence explains why large things are not seen in two places at once. It does not settle the question.`,
      d: ['quantum-theory'] },

    { id: 'causal-order', k: 'op', c: 14.0, r: 20, l: 'No fixed order|of events', t: 'A world with no fixed order of events', s: 'Open',
      x: R`Put a mass in a superposition of two places. Each place bends spacetime in its own way, so the light cones are in a superposition too, and with them the order of cause and effect. The setting and S2 both assume a fixed order. Theories in which the order itself is uncertain have been sketched. None is known to give back the formula at long distances.`,
      d: ['einstein'] }
  ];
})());
