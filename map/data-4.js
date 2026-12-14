/* Proof map data, part 4 of 4: quantum fields, quantum electrodynamics, holography, and more
   open questions. A checked box names Lean theorems from files that the root file imports. */
window.MAP_NODES = (window.MAP_NODES || []).concat((function () {
  const R = String.raw;
  return [
    { id: 'fock', k: 'pr', c: 8.6, r: 12, l: 'Adding and removing|identical particles', t: 'Adding and removing identical particles', s: 'Step 8',
      x: R`One operation adds a particle to a mode and another removes one. If the two obey the rule below, Lean proves that each added particle raises the energy by its own amount, that energies add, that the order in which particles are added does not matter, and that a counter reads off how many there are. So these are identical particles, of the kind called bosons. With a plus sign in the rule, adding the same particle twice gives zero. That is the exclusion principle, and those particles are fermions. Lean builds both kinds, so neither rule is empty: polynomials for bosons and an exterior algebra for fermions. Swapping two bosons multiplies their state by +1, and swapping two fermions in different modes multiplies it by -1. Those are the two cases of the exchange sign.`,
      eq: R`a_i\,a_j^{\dagger}-a_j^{\dagger}\,a_i=\delta_{ij}`,
      g: R`The rule below is the starting point. That nature uses these two rules and no other is the box on exchange above.`,
      lean: ['QuantumField:energy_ladder', 'QuantumField:quanta_energy', 'QuantumField:quanta_are_bosons', 'QuantumField:number_reads_count', 'QuantumField:exclusion', 'QuantumField:fermi_exchange', 'QuantumField:occupation_zero_or_one', 'QuantumField:fermi_two_quanta_ne_zero', 'QuantumField:fock_commutator', 'QuantumField:fock_quanta_ne_zero', 'QuantumField:fermiModel_rules', 'QuantumField:boson_exchange_sign', 'QuantumField:fermi_exchange_sign'],
      d: ['exchange', 'exclusion'] },

    { id: 'free-field', k: 'pr', c: 8.8, r: 13, l: 'A free field,|built exactly', t: 'A free field, built exactly', s: 'Step 8',
      x: R`Put one oscillator at each point of a finite grid and tie each to its neighbors. Lean proves that the field obeys the wave equation below, with differences between neighbors in place of derivatives. In the right coordinates it is a set of independent oscillators, one for each wave. Lean then builds the field and finds every energy level: a whole number of quanta in each wave, and nothing else. The empty state is the lowest, and up to a factor it is the only lowest one. On a grid of spacing \(a\), a wave of wave number \(k\) has \(\omega^2=m^2+k^2\) up to an error of at most \(k^4a^2/12\). That is the relation between the energy and the momentum of a particle of mass \(m\). So the particles above are the ripples of a field.`,
      eq: R`\ddot\phi=\nabla^{2}\phi-m^{2}\phi,\qquad H=\sum_k\omega_k\big(a_k^{\dagger}a_k+\tfrac12\big)`,
      g: R`Space is a finite grid of points, and the waves are compared in one dimension. The limit of a fine grid is taken only for the relation between \(\omega\) and \(k\). The field interacts with nothing. The rule \(qp-pq=i\) for the field and its rate of change at each point is the starting point, as it is for position and momentum.`,
      lean: ['QuantumField:rate_position', 'QuantumField:rate_momentum', 'QuantumField:lattice_klein_gordon', 'QuantumField:klein_gordon_on_a_ring', 'QuantumField:mode_commutator', 'QuantumField:hamiltonian_eq_modes', 'QuantumField:normal_modes_exist', 'QuantumField:lattice_fock_model', 'QuantumField:ring_fock_levels', 'QuantumField:fock_levels', 'QuantumField:fock_energy_floor', 'QuantumField:fock_vacuum_unique', 'QuantumField:finitely_many_levels_below', 'QuantumField:lattice_dispersion', 'QuantumField:continuum_limit', 'QuantumField:continuum_error', 'QuantumField:klein_gordon_plane_wave', 'QuantumField:moving_body_solves_klein_gordon', 'QuantumField:mass_shell_wave'],
      d: ['fock', 'schrodinger', 'particle'] },

    { id: 'wave-equation', k: 'pr', c: 8.2, r: 14, l: 'A slow particle|obeys Schrödinger’s|wave equation', t: 'A slow particle obeys Schrödinger’s wave equation', s: 'Step 8',
      x: R`Take a wave of the free field with wave number \(k\) and remove the steady phase of its rest energy \(m\). What is left has frequency \(\sqrt{m^2+k^2}-m\). Lean proves that this differs from \(k^2/2m\) by at most \(k^4/8m^3\), and that a plane wave obeys the equation below exactly when its frequency is \(k^2/2m\). So the wave of a slow quantum obeys Schrödinger's wave equation up to that small error. A finite sum of such waves has a residual at most the sum of those single-wave errors. This fixes the \(H\) of a free particle, which the Schrödinger box leaves open.`,
      eq: R`i\,\partial_t\psi=-\frac{1}{2m}\,\nabla^{2}\psi`,
      g: R`Checked for a finite sum of plane waves in one dimension of space, with \(\hbar=c=1\). The error of the sum is at most the sum of the single-wave errors.`,
      lean: ['QuantumField:remove_rest_phase', 'QuantumField:slow_limit', 'QuantumField:kinetic_limit', 'QuantumField:schrodinger_plane_wave', 'QuantumField:slow_quantum_obeys_schrodinger', 'QuantumField:schrodingerResidual_const_mul', 'QuantumField:schrodingerResidual_sum', 'QuantumField:slow_packet_obeys_schrodinger'],
      d: ['free-field', 'schrodinger'] },

    { id: 'exchange-force', k: 'pr', c: 5.5, r: 14, l: 'Forces come from|exchanged quanta', t: 'Forces come from exchanged quanta', s: 'Step 9',
      x: R`Hold two sources fixed in a free field. Lean proves that the field settles around them and that every energy level moves down by the amount below. Nothing is neglected. The part that needs both sources is their potential energy. On the smallest grid it is negative for like sources. So a field of spin 0 makes like sources attract, and the field carries the force.`,
      eq: R`E=E_{0}-\tfrac12\,J^{T}K^{-1}J`,
      g: R`The sign is checked on the smallest grid, which has two points. The sources are fixed numbers. They are not particles of their own.`,
      lean: ['QuantumField:sourced_hamiltonian', 'QuantumField:sourced_hamiltonian_eq_modes', 'QuantumField:two_source_energy', 'QuantumField:like_sources_attract'],
      d: ['free-field'] },

    { id: 'dirac', k: 'pr', c: 6.2, r: 12, l: 'Dirac spinors|and the mass shell', t: 'Dirac spinors and the mass shell', s: 'Step 8',
      x: R`For a symbol linear in momentum, squaring to the relativistic quadratic form is equivalent to the Clifford rule. Complex matrix representations have dimension divisible by four. Lean checks the two two-dimensional eigenspaces on the massive shell, spin one half, and the change of sign under a full turn.`,
      eq: R`\gamma^{\mu}\gamma^{\nu}+\gamma^{\nu}\gamma^{\mu}=2\,\eta^{\mu\nu}`,
      lean: ['QED:dirac_square_iff_clifford', 'QED:dirac_solution_iff', 'QED:clifford_dimension', 'QED:dirac_two_plus_two', 'QED:dirac_spin_half', 'QED:turn_intertwines', 'QED:boost_intertwines', 'QED:full_turn'],
      d: ['particle', 'half-steps'] },

    { id: 'gauge-principle', k: 'pr', c: 2.8, r: 15, l: 'A local phase|needs a field', t: 'A phase that varies from place to place needs a field', s: 'Step 9',
      x: R`Let the phase of a charged wave vary from place to place. Lean proves that the plain derivative keeps its form only when the phase is constant. Add a field \(A_\mu\) to the derivative. Then the form is kept exactly when \(A_\mu\) shifts by the gradient of the phase. That shift leaves the field strength of Maxwell's equations unchanged, and two such derivatives fail to commute by exactly that field strength (Weyl 1929).`,
      eq: R`D_\mu=\partial_\mu-ieA_\mu,\qquad D_\mu D_\nu-D_\nu D_\mu=-ie\,F_{\mu\nu}`,
      g: R`That the phase may vary freely from place to place is the starting point. The fields here are ordinary functions, not operators.`,
      lean: ['QEDGauge:plain_derivative_iff', 'QEDGauge:gauge_principle', 'QEDGauge:field_unchanged', 'QEDGauge:cov_commutator', 'QEDGauge:gauge_transformed_solution'],
      d: ['maxwell'] },

    { id: 'qed', k: 'pr', c: 3.4, r: 16, l: 'QED: light and|charged matter|fit together', t: 'Quantum electrodynamics: light and charged matter fit together', s: 'Step 9',
      x: R`Dirac's equation coupled to Maxwell's through \(D_\mu\). Lean proves that the electron's current \(j\) does not change under a change of phase and that it is conserved. Maxwell's equations demand that of any source, so the two equations fit, and the pair keeps its form when the phase varies from place to place. At the lowest order of scattering, Lean inverts the equations of the photon and of the electron and shows that the choice of gauge drops out for a conserved current. It proves that the amplitude for light scattering off an electron does not change when a polarization is shifted along its own momentum. Compton's formula for the change of wavelength follows from the conservation of energy and momentum.`,
      eq: R`\big(\gamma^{\mu}D_{\mu}+m\big)\psi=0,\qquad \partial^{\mu}F_{\mu\nu}=-e\,j_{\nu}`,
      g: R`The fields are ordinary functions, not operators. The rules that say which diagrams to add are taken as given, and only the lowest order is treated. The loops, whose corrections match experiment to better than one part in a billion, are cited. Whether the full theory exists is an open box below.`,
      lean: ['QEDGauge:current_gauge_invariant', 'QEDGauge:current_conserved', 'QEDGauge:dirac_source_conserved', 'QEDGauge:maxwell_dirac_gauge', 'QEDScattering:photon_right_inverse', 'QEDScattering:photon_conserved', 'QEDScattering:photon_maxwell', 'QEDScattering:electron_inverse', 'QEDScattering:vertex_identity', 'QEDScattering:compton_ward', 'QEDScattering:compton_gauge', 'QEDScattering:compton_shift', 'QEDScattering:forward_rest'],
      d: ['dirac', 'gauge-principle', 'maxwell', 'given-cast~'] },

    { id: 'coulomb', k: 'pr', c: 3.4, r: 17, l: 'Coulomb’s law from|one exchanged photon', t: 'Coulomb’s law from one exchanged photon', s: 'Step 9',
      x: R`Two charges at rest exchange one photon. Lean proves that the exchange has strength \(q_1q_2/k^2\) at wave number \(k\), whatever gauge is chosen. Turned back into a function of distance, that is the energy below, which falls as one over the distance. The force is its slope. It points along the line between the charges, falls as the inverse square of the distance, and pushes like charges apart.`,
      eq: R`V(r)=\frac{q_1q_2}{4\pi\varepsilon_0\,r},\qquad F=\frac{q_1q_2}{4\pi\varepsilon_0\,r^{2}}`,
      g: R`That the exchange of one photon gives the energy between two charges is the rule of the lowest order. It is taken as given. The step from wave number to distance is proved against smooth test functions, because the integral does not converge on its own.`,
      lean: ['QEDScattering:static_exchange', 'QEDScattering:rest_exchange', 'QEDCoulomb:fourier_inverse_square', 'QEDCoulomb:coulomb_from_exchange', 'QEDCoulomb:poisson_point_source', 'QEDCoulomb:coulomb_force', 'QEDCoulomb:force_sign'],
      d: ['qed'] },

    { id: 'g-two', k: 'ci', c: 5.0, r: 16, l: 'The electron’s|magnet: g = 2', t: 'The electron’s magnet: g = 2', s: 'Step 9',
      x: R`Squaring Dirac's equation in a magnetic field shows the spin counted twice next to motion in a circle, so \(g=2\) (Dirac 1928). Experiment finds 2.0023, and the excess comes from loops (Schwinger 1948). Not yet checked here.`,
      eq: R`(\gamma\cdot D)^{2}=D^{2}+eB\,(L_z+2S_z)+\dots`,
      d: ['dirac', 'gauge-principle'] },

    { id: 'alpha', k: 'pr', c: 3.4, r: 18, l: 'The strength of QED|is a pure number', t: 'The strength of QED is a pure number', s: 'Step 10',
      x: R`From the charge of the electron, \(\hbar\), \(c\) and \(\varepsilon_0\) there is one combination without units, up to powers. It compares the energy between two electrons with \(\hbar c\) divided by their distance. Lean checks that it does not depend on the units used, and that the measured values put \(1/\alpha\) between 137.03599915 and 137.03599920. Lean also checks that any positive value would do as well. Nothing in the axioms fixes it.`,
      eq: R`\alpha=\frac{e^{2}}{4\pi\varepsilon_{0}\hbar c}\approx\frac{1}{137.036}`,
      g: R`The measured values of the charge, of Planck's constant and of \(\varepsilon_0\) are typed in.`,
      lean: ['QEDCoulomb:dimensionless_iff', 'QEDCoulomb:alpha_eq_ratio', 'QEDCoulomb:alpha_unit_change', 'QEDCoulomb:alpha_free', 'QEDCoulomb:inverse_alpha_bounds', 'QEDCoulomb:inverse_alpha_value'],
      d: ['coulomb'] },

    { id: 'given-entropy-flow', k: 'as', c: 13.8, r: 16, l: 'Two conditions|on entropy flow', t: 'Two conditions on an entropy current', s: 'Assumed at the edge',
      x: R`Along each light ray, suppose matter has a differentiable entropy flux. Initially it fits within the rate of area loss. Its derivative is bounded by the null energy density times \(2\pi/\hbar\). These are local conditions on matter. We use \(c=k_B=1\).`,
      eq: R`s(0)\le -\frac{\theta(0)}{4G\hbar},\quad s'\le\frac{2\pi}{\hbar}T(k,k)`, d: [] },

    { id: 'screen', k: 'pr', c: 13.65, r: 15, l: 'Curvature seen|by a light ray', t: 'Why the light ray sees the Ricci tensor', s: 'The edge',
      x: R`In a frame aligned with the ray, time and the longitudinal direction cancel in the Ricci contraction. Only two transverse directions remain. Lean also checks that the cosmological term drops out when Einstein’s equation is evaluated on the ray.`,
      eq: R`\operatorname{tr} K=R(k,k)=8\pi G\,T(k,k)`,
      lean: ['LightSheets:atEvent_symmetries', 'LightSheets:atEvent_contraction', 'LightSheets:atEvent_einstein', 'LightSheets:tidal_symm', 'LightSheets:screen_trace', 'LightSheets:null_einstein'],
      d: ['curvature'] },

    { id: 'entropy-bound', k: 'pr', c: 12.95, r: 17, l: 'Entropy through|a sheet of light', t: 'The area bound for a whole light sheet', s: 'The edge',
      x: R`Focusing propagates the initial entropy inequality along a ray. Integrating with the changing area and then over a measure of rays gives the generalized covariant entropy bound. Rays may stop at different distances. The final area may reach zero. This constrains entropy crossing the sheet, a narrower claim than H.`,
      eq: R`S\le\frac{A_0-A_1}{4G\hbar}`,
      g: R`Einstein’s equation, geodesic deviation, initially vanishing twist, regular rays before the final cut, the two local flow conditions and integrable totals.`,
      lean: ['Holography:twist_free_stays_twist_free', 'Holography:covariant_entropy_bound_for_bundle', 'LightSheets:Beam.Conditions.trace', 'LightSheets:Beam.Conditions.bound', 'LightSheets:light_sheet_bound'],
      d: ['screen', 'focusing', 'einstein', 'given-entropy-flow'] },

    { id: 'given-slab', k: 'as', c: 11.85, r: 17, l: 'Two views of|the same slab', t: 'Two light sheets cross the same slab', s: 'Assumed at the edge',
      x: R`Use equal initial area units and zero initial expansion. Both directions measure the same total entropy. Their focusing budgets match under reversal. With no shear and nonnegative null energy the budget can be the energy density itself. Otherwise it must also account for shear.`, d: [] },

    { id: 'bekenstein', k: 'pr', c: 12.8, r: 18, l: 'Bekenstein’s|width bound', t: 'Bekenstein’s bound from opposite light sheets', s: 'The edge',
      x: R`A ray weights energy by the distance to its far end. The opposite ray weights it by the distance to the near end. Those distances add to the width \(2R\). Lean derives the bound for a measured family of ray pairs and checks when it fits below the quarter-area expression.`,
      eq: R`S\le \frac{2\pi R E}{\hbar}`,
      g: R`Here E integrates the focusing budget over the initial transverse measure. Identifying E with the mass of an isolated body needs additional physics.`,
      lean: ['Bekenstein:shear_free', 'Bekenstein:Slab.area_second', 'Bekenstein:Slab.moment', 'Bekenstein:paired_rays', 'Bekenstein:width_bound', 'Bekenstein:bekenstein_bound', 'Holography:bekenstein_le_area_bound_iff'],
      d: ['entropy-bound', 'given-slab'] },

    { id: 'ads', k: 'pr', c: 15.0, r: 15, l: 'Anti-de Sitter|space in any|dimension', t: 'An exact anti-de Sitter solution in any dimension', s: 'AdS and its boundary',
      x: R`Lean constructs the smooth Poincaré metric in \(d+1\) dimensions, verifies its inverse and Levi-Civita connection, then computes every curvature component. The curvature is constant, \(-1/L^2\). For \(d=2\), Einstein’s equation holds with \(\Lambda=-1/L^2\).`,
      eq: R`R_{\mu\nu}=-\frac{d}{L^2}g_{\mu\nu},\quad\Lambda=-\frac{d(d-1)}{2L^2}`,
      lean: ['AntiDeSitter:metric_connection', 'AntiDeSitter:smooth_warp', 'AntiDeSitter:smooth_inverse', 'AntiDeSitter:smooth_ads_curvature', 'AntiDeSitter:smooth_ads_ricci', 'AntiDeSitter:smooth_ads_einstein', 'AntiDeSitter:ads_three', 'AntiDeSitter:vacuum_of_ricci'],
      d: ['curvature'] },

    { id: 'ads-scalar', k: 'pr', c: 15, r: 16, l: 'A field near|the AdS boundary', t: 'Scalar modes and the Breitenlohner-Freedman bound', s: 'AdS and its boundary',
      x: R`Contracting the Hessian with the inverse metric gives the Klein-Gordon operator. A radial power \(z^\Delta\) solves the equation exactly at the mass below. Lean classifies smooth radially dependent solutions at and above the threshold. At equality the second solution contains \(\log z\).`,
      eq: R`\Delta(\Delta-d)=m^2L^2,\quad \Delta\in\mathbb R\ \text{possible iff}\ m^2L^2\ge -d^2/4`,
      g: R`For a general leading power, the theorem requires a nonzero limiting coefficient with controlled radial and tangential derivatives.`,
      lean: ['AdSScalar:ads_wave', 'AdSScalar:mass_dimension', 'AdSScalar:real_mode_iff', 'AdSScalar:boundary_dimension', 'AdSScalar:radial_classification', 'AdSScalar:threshold_log'],
      d: ['ads'] },

    { id: 'given-rt', k: 'as', c: 16.25, r: 15, l: 'How to read|boundary entropy', t: 'The Ryu-Takayanagi prescription', s: 'Assumed at the edge',
      x: R`On a static slice in three bulk dimensions, use the least total length of admissible curves divided by \(4G\) as boundary entanglement entropy. We use units \(\hbar=c=k_B=1\). The identification with quantum entanglement is a physical input.`, d: [] },

    { id: 'area-entanglement', k: 'pr', c: 16.25, r: 16, l: 'The shortest arc|for an interval', t: 'The shortest AdS arc and its entropy', s: 'AdS and its boundary',
      x: R`For endpoints on a semicircle at height \(\epsilon\), Lean proves that the arc minimizes length over differentiable competitors with integrable speed. It computes the exact regulated length. Subtracting the logarithmic expression below from length divided by \(4G\) gives a difference tending to zero. The logarithmic term satisfies strong subadditivity. For two disjoint intervals the shorter pairing switches with a product comparison, and the mutual information is the positive part of that gap. For three intervals the minimum over the five noncrossing pairings is monogamous. The same three facts hold for the regulated length and for its logarithmic limit.`,
      eq: R`S=\frac{c}{3}\log\frac{\ell}{\epsilon}+o(1),\qquad c=\frac{3L}{2G}`,
      g: R`Here \(\ell\) is the boundary width. The central charge labels the coefficient. The length calculation itself uses only geometry. Monogamy is proved for the regulated length and for its logarithmic limit. The identification with entanglement is the Ryu-Takayanagi input.`,
      lean: ['Holography:semicircle_is_shortest', 'Holography:surface_endpoints', 'Holography:surfaceLength_eq', 'Holography:interval_entropy', 'Holography:interval_entropy_limit', 'Holography:strong_subadditivity', 'Holography:pairing_switch', 'Holography:mutual_information', 'Holography:monogamy_products', 'Holography:three_region_monogamy', 'Holography:pairing_switch_reg', 'Holography:mutual_information_reg', 'Holography:monogamy_products_reg', 'Holography:three_region_monogamy_reg'],
      d: ['ads', 'given-rt~'] },

    { id: 'btz', k: 'pr', c: 17.5, r: 16, l: 'A rotating black|hole in AdS₃', t: 'The rotating BTZ black hole', s: 'AdS and its boundary',
      x: R`In ingoing coordinates, the metric remains invertible at both horizons. Lean checks the vacuum equation, the transformation to stationary coordinates and the horizon radii. It derives the surface gravity from the acceleration of the outer null generator. This calculation is local on the angular cover.`,
      eq: R`\kappa=\frac{r_+^2-r_-^2}{L^2 r_+}`,
      lean: ['BTZ:smooth_chart', 'BTZ:local_ads', 'BTZ:btz_curvature', 'BTZ:btz_einstein', 'BTZ:stationary_form', 'BTZ:horizons', 'BTZ:horizon_null', 'BTZ:generator_acceleration'],
      d: ['ads'] },

    { id: 'given-cardy', k: 'as', c: 18.7, r: 16, l: 'Entropy and|temperature rules', t: 'Thermodynamic and conformal inputs', s: 'Assumed at the edge',
      x: R`Assign temperature \(\kappa/(2\pi)\) and entropy equal to the horizon circumference divided by \(4G\). Compare with Cardy’s leading state-counting formula using \(c=3L/(2G)\). For thermal AdS take the classical vacuum energy \(-1/(8G)\).`, d: [] },

    { id: 'cardy', k: 'pr', c: 17.5, r: 17, l: 'Cardy and the|BTZ horizon', t: 'Cardy’s expression matches the BTZ entropy', s: 'AdS and its boundary',
      x: R`The two square roots in Cardy’s expression use the energies \((ML+J)/2\) and \((ML-J)/2\). Their sum gives the outer circumference divided by \(4G\), including the extremal limit. Lean also verifies the rotating first law along differentiable variations of both radii.`,
      eq: R`S=\frac{2\pi r_+}{4G},\qquad dM=T\,dS+\Omega\,dJ`,
      lean: ['BTZ:chiral_energies', 'BTZ:rotating_cardy', 'BTZ:first_law', 'BTZ:extremal', 'Holography:btz_entropy_eq_cardy'],
      d: ['btz', 'given-cardy'] },

    { id: 'hawking-page', k: 'pr', c: 17.5, r: 18, l: 'The Hawking-Page|transition', t: 'Thermal AdS or a black hole?', s: 'AdS and its boundary',
      x: R`At fixed temperature and zero rotation, the equilibrium radius minimizes the black hole free energy. Comparing that minimum with thermal AdS gives one crossing. Below it thermal AdS has lower free energy. Above it the black hole does. This compares two classical candidates.`,
      eq: R`T_c=\frac{1}{2\pi L},\quad r_+(T_c)=L`,
      lean: ['BTZ:thermal_lapse', 'BTZ:equilibrium_temperature', 'BTZ:free_energy_minimum', 'BTZ:hawking_page', 'BTZ:crossing_radius'],
      d: ['btz', 'given-cardy'] },


    { id: 'boundary-gravity', k: 'pr', c: 15, r: 17, l: 'Gravity from two|boundary waves', t: 'A reversible boundary description of classical gravity', s: 'AdS and its boundary',
      x: R`Let the two unknown coefficients of a three-dimensional metric depend on time, radius and position. Einstein’s equations and a flat boundary remove their radial dependence. The remaining equations say that the sum and difference travel in opposite directions. Lean proves that reading out these two waves and reconstructing the solution are inverse operations in both orders.`,
      eq: R`P+Q=F(t+x),\qquad P-Q=H(t-x)`,
      g: R`Smooth vacuum Einstein gravity in a fixed ingoing Bondi gauge on the angular cover, with negative cosmological constant. The result concerns classical solutions in this family.`,
      lean: ['AdSGravity:bulk_connection', 'AdSGravity:einstein_iff_ricci', 'AdSGravity:radial_ode', 'AdSGravity:vacuum_iff_conserved', 'AdSBoundary:exclude_growing', 'AdSBoundary:field_equations', 'AdSBoundary:solution_reconstruct', 'AdSBoundary:readout_reconstruct', 'AdSBoundary:reconstruct_readout', 'AdSBoundary:correspondence', 'AdSBoundary:solution_values'],
      d: ['ads', 'btz'] },

    { id: 'boundary-stress', k: 'pr', c: 15.15, r: 18, l: 'One stress tensor,|one bulk metric', t: 'The stress tensor fixes the classical metric', s: 'AdS and its boundary',
      x: R`Start on a flat boundary with one time and one space coordinate. Supply a smooth symmetric tensor with zero trace and zero divergence. There is exactly one metric in the preceding family whose finite coefficients at infinity give that tensor. Conversely each such metric has exactly one boundary tensor. The proof takes the limits at fixed boundary time and position.`,
      eq: R`T_{ab}=T_{ba},\quad T^a{}_a=0,\quad \partial^a T_{ab}=0`,
      g: R`Stress is measured in geometric units. Uniqueness is in this coordinate gauge and solution class.`,
      lean: ['AdSStress:Ward', 'AdSStress:solution_of_ward', 'AdSStress:ward_of_solution', 'AdSStress:stressEquiv', 'AdSStress:has_stress_iff', 'AdSStress:unique_metric', 'AdSStress:unique_stress'],
      d: ['boundary-gravity'] },

    { id: 'central-charge', k: 'pr', c: 16.32, r: 18, l: 'How stress changes|under a conformal|transformation', t: 'The classical central charge from the metric', s: 'AdS and its boundary',
      x: R`A conformal displacement of the boundary extends into the bulk. Lean differentiates the metric along that vector field. The two boundary stresses transform separately, each with a third derivative of the displacement. A cubic displacement determines the coefficient uniquely. It gives the same central charge that appears in the interval and black hole formulas.`,
      eq: R`\delta T=XT'+2X'T-\frac{c}{12}X''',\qquad c=\frac{3L}{2G}`,
      g: R`The normalization matches the two constant stresses to the rotating black hole energies. The result is a classical transformation law.`,
      lean: ['AdSSymmetry:variation', 'AdSSymmetry:chiral_variation', 'AdSSymmetry:btz_scale', 'AdSSymmetry:central_charge', 'AdSSymmetry:bulk_to_ward'],
      d: ['boundary-gravity', 'cardy'] },

    { id: 'ads-killing', k: 'pr', c: 18.7, r: 18, l: 'The AdS₃ Killing|equations', t: 'Which displacements preserve the vacuum metric?', s: 'AdS and its boundary',
      x: R`Starting with an arbitrary vector field, the Killing equations determine its radial dependence and leave two chiral boundary profiles. A profile with vanishing third time derivative is quadratic, and each quadratic is the projective action of one traceless two by two matrix. The pair of matrices is unique. The Lie bracket of the bulk fields is the field of the two matrix commutators, and the two chiral copies commute.`,
      eq: R`[X_{M,N},X_{P,Q}]=X_{[M,P],[N,Q]}`,
      lean: ['AdSKilling:radial', 'AdSKilling:conformal', 'AdSKilling:killing_iff', 'AdSKilling:is_polynomial', 'AdSKilling:projective_onto', 'AdSKilling:projective_injective', 'AdSKilling:projective_bracket', 'AdSKilling:killing_sl', 'AdSKilling:killingVector_unique', 'AdSKilling:killingVector_bracket'],
      d: ['boundary-gravity'] },

    { id: 'holographic-theory', k: 'op', c: 15.6, r: 19, l: 'A holographic theory|of gravity', t: 'A holographic theory of gravity', s: 'Open',
      x: R`Maldacena's conjecture (1997): quantum gravity in anti-de Sitter space is exactly a quantum field theory without gravity that lives on the boundary. If true, it is a complete quantum theory of gravity for such a space, and H holds in it. It has passed many tests. It is not proved.`,
      d: ['entropy-bound', 'boundary-stress', 'central-charge', 'ads-killing', 'ads-scalar', 'area-entanglement', 'cardy', 'hawking-page'] },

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

/* Theorems proved in the latest pass. The map draws these boxes and names in green.
   Replace this list when the next pass lands, so green keeps meaning the latest proofs. */
window.MAP_RECENT = [
  { id: 'obeys-axioms', name: 'state_entropy_eq_shannon', say: 'The entropy of a state is the Shannon entropy of its odds.' },
  { id: 'obeys-axioms', name: 'equal_levels_entropy', say: 'W equally likely levels have entropy k log W.' },
  { id: 'obeys-axioms', name: 'shannon_le_log', say: 'The entropy of any odds is at most k log W.' },
  { id: 'obeys-axioms', name: 'shannon_eq_log_iff', say: 'Equality holds exactly when the outcomes are equally likely.' }
];
