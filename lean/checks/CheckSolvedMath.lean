import math.SourceCodingRate
import math.WeylScale
import math.CanonicalDomains
import math.PointerRecords
import math.EntropicUncertainty
import math.GibbsBalance
import math.PetzMarkov
import math.MeasurementDisturbance
import math.RegisterSynthesis
import math.LineGaussians
import math.BornScattering
import math.HermiteRodrigues
import math.OscillatorPackets
import math.PauliShell
import math.BosonGround
import math.CHSHMixed
import math.CHSHOutcomes
import math.SwitchInstruments
import math.ContinuousCasimir
import math.AdSIntegration
import math.AdSCenter
import math.RandomAccessDecoders
import math.ErasureScale
import math.GasArrow
import math.FamilyRatios
import math.MajoranaCharge
import math.VacuumHorizon
import math.AdSVisible
import math.AdSInducedMetric
import math.AdSMaxwell
import math.AcceleratingScale
import math.BTZEscape
import math.FluidHorizons
import math.AdSHolonomyCharges
import math.HyperbolicExistence
import math.HyperbolicChart
import math.CauchyAtlas
import math.CurvedGauss
import math.MaxwellCovariant
import math.MaxwellNaturality
import math.CurvedSpacetimeMaxwell
import math.ThetaRotor
import math.OpticalNormalization
import math.OpticalDensity
import math.HyperbolicResponse
import math.OpticalEnergy
import math.OpticalComparison
import math.MaxwellGeometricOptics
import math.VacuumShifts
import math.NullDustVacuum
import math.TensorHelicity
import math.DispersiveCutoffs
import math.SymmetricEnergy
import math.TensorPackets
import math.GravitonDispersion

/-!
# Verified statements removed from the MATH SOLVED queue

The order follows the proof index in problems/math/solved.
Run `lake env lean checks/CheckSolvedMath.lean` after building its imports.
-/

open Theory

-- 1. entropy-to-record-count
#print axioms SourceCoding.rate_achievable
#print axioms SourceCoding.strong_converse
#print axioms SourceCoding.stochastic_converse

-- 2. uncertainty-relation
#print axioms Weyl.Model.scaled_weyl
#print axioms Weyl.Model.irreducible
#print axioms CanonicalDomains.position_closure
#print axioms CanonicalDomains.position_domain
#print axioms CanonicalDomains.position_maximal
#print axioms CanonicalDomains.phase_shifts
#print axioms CanonicalDomains.momentum_closure
#print axioms CanonicalDomains.derivative_graph
#print axioms CanonicalDomains.momentum_domain
#print axioms CanonicalDomains.translations

-- 3. single-measurement-outcome
#print axioms Pointer.pointer_slots
#print axioms Pointer.support_iff
#print axioms Pointer.two_branches
#print axioms Pointer.record_weights
#print axioms Pointer.persistent_record

-- 4. conditional-entropy
#print axioms BasisPinching.uncertainty
#print axioms BasisPinching.perfect_prediction
#print axioms BasisPinching.sharp

-- 5. capture-record-bound
#print axioms GibbsBalance.spectrum
#print axioms GibbsBalance.relative
#print axioms GibbsBalance.balance
#print axioms GibbsBalance.sharp

-- 6. strong-subadditivity
#print axioms ResolventSpan.separate
#print axioms Petz.intertwine
#print axioms Petz.completed_sum
#print axioms Petz.equality_iff
#print axioms Petz.markov_recover
#print axioms Petz.markov_iff

-- 7. measurement-disturbance
#print axioms SharpInstrument.repeatable_iff
#print axioms SharpInstrument.output_support
#print axioms SharpInstrument.conditional_state
#print axioms SharpInstrument.luders
#print axioms SharpInstrument.degenerate_example
#print axioms Helstrom.minimum_error
#print axioms Helstrom.perfect_iff_orthogonal
#print axioms Dephasing.isometry
#print axioms Dephasing.tradeoff

-- 8. universal-two-qubit-interactions
#print axioms RegisterCircuit.cnot_z
#print axioms RegisterCircuit.exact_synthesis
#print axioms RegisterCircuit.finite_alphabet
#print axioms RegisterCircuit.alphabet_elementary
#print axioms RegisterCircuit.approximate
#print axioms RegisterCircuit.uniform_bound
#print axioms RegisterCircuit.state_error
#print axioms RegisterCircuit.zero_wires

-- 9. position-momentum-uncertainty
#print axioms Line.FiniteMoments.commutator
#print axioms Line.constant_of_weak_zero
#print axioms Line.FiniteMoments.uncertainty
#print axioms Line.FiniteMoments.spread_uncertainty

-- 10a. schrodinger-wave-equation, wave operators and uniform scattering amplitude
#print axioms SchrodingerMath.Scattering.laplacian
#print axioms SchrodingerMath.Scattering.three_dimensional
#print axioms SchrodingerMath.Born.helmholtz
#print axioms SchrodingerMath.Born.far_field
#print axioms SchrodingerMath.Born.scattering

-- 10b. schrodinger-wave-equation, Hermite basis and packet motion
#print axioms Oscillator.rodrigues
#print axioms Oscillator.normalization
#print axioms Oscillator.total
#print axioms Oscillator.eigenfunction
#print axioms Oscillator.test_formula
#print axioms Oscillator.closure_eq
#print axioms Oscillator.eigenbasis
#print axioms Oscillator.evolution_graph
#print axioms Oscillator.schrodinger
#print axioms Oscillator.rotation
#print axioms Oscillator.moments
#print axioms Oscillator.packet_motion
#print axioms Oscillator.gaussian
#print axioms Oscillator.gaussian_solution

-- 11. particle-representation-equivalence
#print axioms PauliLubanski.SpinSpace.square
#print axioms PauliLubanski.SpinSpace.quantized
#print axioms PauliLubanski.volume_identity
#print axioms PauliLubanski.orbital_cancellation
#print axioms PauliLubanski.intrinsic
#print axioms PauliLubanski.invariant
#print axioms PauliLubanski.no_translation
#print axioms PauliLubanski.massive
#print axioms PauliLubanski.null_square
#print axioms PauliLubanski.helicity
#print axioms PauliLubanski.has_massive_section
#print axioms PauliLubanski.has_null_section
#print axioms PauliLubanski.massive_orbit
#print axioms PauliLubanski.helicity_orbit

-- 12. static-source-interaction
#print axioms FiniteBosons.gram
#print axioms FiniteBosons.total
#print axioms FiniteBosons.adjoint
#print axioms FiniteBosons.weyl
#print axioms FiniteBosons.Raises.displace
#print axioms FiniteBosons.Lowers.displace
#print axioms FiniteBosons.domain_iff
#print axioms FiniteBosons.preserves
#print axioms FiniteBosons.H_apply
#print axioms FiniteBosons.conjugation
#print axioms FiniteBosons.H_graph
#print axioms FiniteBosons.self_adjoint
#print axioms FiniteBosons.coherent_norm
#print axioms FiniteBosons.coherent_eigen
#print axioms FiniteBosons.ground
#print axioms FiniteBosons.lower_bound
#print axioms FiniteBosons.ground_unique
#print axioms FiniteBosons.overlap

-- 13. tsirelson-bound
#print axioms Rigidity.squares
#print axioms Rigidity.upper
#print axioms Rigidity.anticommutator
#print axioms Rigidity.interchange
#print axioms Rigidity.factors
#print axioms Rigidity.right_z
#print axioms Rigidity.right_x
#print axioms Rigidity.stabilizers
#print axioms Rigidity.gap
#print axioms Rigidity.robust
#print axioms Rigidity.vanishing
#print axioms Rigidity.maximal
#print axioms Rigidity.sharp
#print axioms Rigidity.robust_absolute
#print axioms Rigidity.Certified.outcomes
#print axioms Rigidity.certify
#print axioms Rigidity.mixed_pair

-- 14. superposed-causal-orders
#print axioms OrderSwitch.unitary
#print axioms OrderSwitch.pauli_switch
#print axioms OrderSwitch.interference
#print axioms OrderSwitch.dephased
#print axioms OrderSwitch.complete
#print axioms OrderSwitch.earlier
#print axioms OrderSwitch.branch_output
#print axioms OrderSwitch.coarse
#print axioms OrderSwitch.branch_weights
#print axioms OrderSwitch.independent
#print axioms OrderSwitch.separate_labs

-- 15. continuous-spin-labels
#print axioms ContinuousGenerators.projected_rate
#print axioms ContinuousGenerators.decompose
#print axioms ContinuousGenerators.dense
#print axioms ContinuousGenerators.weights
#print axioms ContinuousGenerators.tower
#print axioms ContinuousGenerators.translation_rate
#print axioms ContinuousGenerators.orbit_radius
#print axioms ContinuousGenerators.actual
#print axioms ContinuousGenerators.represents
#print axioms ContinuousGenerators.rotation_eigenvalue
#print axioms ContinuousGenerators.quadratic
#print axioms ContinuousGenerators.casimir
#print axioms ContinuousGenerators.shell
#print axioms ContinuousGenerators.magnitude
#print axioms ContinuousGenerators.extension
#print axioms ContinuousGenerators.packets

-- 16. ads-killing-fields
#print axioms AdSGlobal.det_coords
#print axioms AdSGlobal.identify
#print axioms AdSGlobal.isometry
#print axioms AdSGlobal.identify_action
#print axioms AdSGlobal.action
#print axioms AdSGlobal.joint
#print axioms AdSGlobal.global_kernel
#print axioms AdSGlobal.det_exp
#print axioms AdSGlobal.flow_add
#print axioms AdSGlobal.integrated
#print axioms AdSGlobal.patch_derivative
#print axioms AdSGlobal.chart_metric
#print axioms AdSGlobal.patch_velocity
#print axioms AdSGlobal.integrates
#print axioms AdSGlobal.all_fields
#print axioms AdSGlobal.productChart
#print axioms AdSGlobal.Universal.covering
#print axioms AdSGlobal.Universal.lifted
#print axioms AdSGlobal.Universal.projects
#print axioms AdSGlobal.covering_hyperboloid
#print axioms AdSGlobal.center_iff
#print axioms AdSGlobal.lifted_kernel
#print axioms AdSGlobal.universal_kernel
#print axioms AdSGlobal.centerIso
#print axioms AdSGlobal.kernel_upstairs

-- 17. fixed-bit-density-obstruction
#print axioms RandomAccess.fair
#print axioms RandomAccess.binary_gain
#print axioms RandomAccess.preserved
#print axioms RandomAccess.counting
#print axioms RandomAccess.nayak
#print axioms RandomAccess.decoded_miss
#print axioms RandomAccess.finite_decoders
#print axioms RandomAccess.square_code
#print axioms RandomAccess.one_qubit

-- 18. horizon-bound-equality
#print axioms Quasistatic.swap_unitary
#print axioms Quasistatic.step
#print axioms Quasistatic.after_swap
#print axioms Quasistatic.reset
#print axioms Quasistatic.zero_error
#print axioms Quasistatic.cost_eq
#print axioms Quasistatic.excess
#print axioms Quasistatic.uniform_error
#print axioms Quasistatic.quasistatic_cost
#print axioms Quasistatic.erasure_cost
#print axioms Quasistatic.rescaled_limit

-- 19. cosmic-initial-conditions
#print axioms TestGas.expanding
#print axioms TestGas.mass_shell
#print axioms TestGas.unit_speed
#print axioms TestGas.energy_derivative
#print axioms TestGas.hamilton
#print axioms TestGas.flow_add
#print axioms TestGas.shell_invariant
#print axioms TestGas.cap_volume
#print axioms TestGas.shell_volume
#print axioms TestGas.cosine_cdf
#print axioms TestGas.period_uniform
#print axioms TestGas.profile_pos
#print axioms TestGas.boundary_window
#print axioms TestGas.initial_density
#print axioms TestGas.invariant
#print axioms TestGas.initial_hit
#print axioms TestGas.mixed_hit
#print axioms TestGas.microscopic_invariance
#print axioms TestGas.allowed
#print axioms TestGas.finite_sample
#print axioms TestGas.unique_cell
#print axioms TestGas.transport
#print axioms TestGas.fixed_volume
#print axioms TestGas.positive_cell
#print axioms TestGas.volume_eq
#print axioms TestGas.gain_pos
#print axioms TestGas.growth_rate
#print axioms TestGas.growth
#print axioms TestGas.arrow
#print axioms CountCells.partition
#print axioms CountCells.cell_mass
#print axioms CountCells.frequency
#print axioms CountCells.log_card
#print axioms CountCells.mass_rate
#print axioms CountCells.almost_sure_rate

-- 20. cp-violation-three-families
#print axioms FamilyMixing.diag_singular
#print axioms FamilyMixing.prescribe_left
#print axioms FamilyMixing.realize
#print axioms FamilyMixing.common_scale
#print axioms FamilyMixing.one_higgs
#print axioms FamilyMixing.attainable_iff
#print axioms FamilyMixing.no_quartet
#print axioms FamilyMixing.three_needed
#print axioms FamilyMixing.example_value
#print axioms FamilyMixing.extra_unitary
#print axioms FamilyMixing.extra_violates
#print axioms FamilyMixing.rephasing
#print axioms FamilyMixing.basis_independent
#print axioms FamilyMixing.conjugation_obstruction
#print axioms FamilyMixing.threshold
#print axioms FamilyMixing.families
#print axioms FamilyMixing.ratios
#print axioms FamilyMixing.nonunique

-- 21. majorana-charge-quantization
#print axioms Majorana.takagi
#print axioms Majorana.coupled
#print axioms Majorana.involution
#print axioms Majorana.antilinear
#print axioms Majorana.hermitian
#print axioms Majorana.fixed
#print axioms Majorana.independent
#print axioms Majorana.eigenfield
#print axioms Majorana.modes
#print axioms Majorana.bilinear_transform
#print axioms Majorana.neutral
#print axioms Majorana.dirac_invariant
#print axioms Majorana.charged_dirac
#print axioms Majorana.fixed_phase
#print axioms Majorana.mass_and_charge
#print axioms ChargeTests.neutrinoCharges

-- 22a. horizon-temperature, vacuum scale and observer radius
#print axioms FlatExpansion.inverse
#print axioms FlatExpansion.torsion
#print axioms FlatExpansion.compatible
#print axioms FlatExpansion.connection_eq
#print axioms FlatExpansion.ricci_formula
#print axioms FlatExpansion.scalar_formula
#print axioms FlatExpansion.einstein_formula
#print axioms FlatExpansion.components
#print axioms FlatExpansion.Solution.equations
#print axioms FlatExpansion.vacuum_solution
#print axioms FlatExpansion.vacuum
#print axioms FlatExpansion.on_interval
#print axioms FlatExpansion.limiting_distance
#print axioms FlatExpansion.exponential_horizon
#print axioms FlatExpansion.flat_vacuum

-- 23a. anti-de-sitter-metric, universal cover and Poincaré coordinates
#print axioms PoincareAdS.universal
#print axioms PoincareAdS.global_time
#print axioms PoincareAdS.time_periods
#print axioms PoincareAdS.patchChart
#print axioms PoincareAdS.plus_embed
#print axioms PoincareAdS.depth_embed
#print axioms PoincareAdS.chart_embed
#print axioms PoincareAdS.reconstruct
#print axioms PoincareAdS.closedChart
#print axioms PoincareAdS.boundary_limit
#print axioms PoincareAdS.visible_iff
#print axioms PoincareAdS.projects_lift
#print axioms PoincareAdS.unique_lift
#print axioms PoincareAdS.diamond
#print axioms PoincareAdS.section_diff
#print axioms PoincareAdS.boundary_metric
#print axioms PoincareAdS.embed_diff
#print axioms PoincareAdS.induced
#print axioms PoincareAdS.logarithmic

-- 23b. anti-de-sitter-metric, conservation and stress balance
#print axioms PoincareAdS.pullback
#print axioms PoincareAdS.balance
#print axioms PoincareAdS.balance_of_potential
#print axioms PoincareAdS.ads_symmetric
#print axioms PoincareAdS.maxwell
#print axioms PoincareAdS.potential_balance

-- 22b. horizon-temperature, convergence and an accelerating counterexample
#print axioms FlatExpansion.finite_light
#print axioms FlatExpansion.future_lub
#print axioms FlatExpansion.future_iff
#print axioms FlatExpansion.future_radius
#print axioms FlatExpansion.future_convergence
#print axioms FlatExpansion.observable_interval
#print axioms FlatExpansion.log_speed
#print axioms FlatExpansion.log_acceleration
#print axioms FlatExpansion.log_no_horizon

-- 24. rotating-btz-black-hole
#print axioms AngularCover.covering
#print axioms AngularCover.at_project
#print axioms AngularCover.descends
#print axioms BTZQuotient.transport_unique
#print axioms BTZQuotient.hyperbolic
#print axioms BTZQuotient.parabolic
#print axioms BTZQuotient.equivariant
#print axioms BTZQuotient.develop_diff
#print axioms BTZQuotient.induced
#print axioms BTZQuotient.angular_norm
#print axioms BTZQuotient.pullback
#print axioms BTZQuotient.read_charges
#print axioms BTZQuotient.exterior_injective
#print axioms BTZQuotient.image_exact
#print axioms BTZQuotient.region_open
#print axioms BTZQuotient.exteriorChart
#print axioms BTZQuotient.regular
#print axioms BTZQuotient.quotient_orbits
#print axioms BTZQuotient.free
#print axioms BTZQuotient.properly_discontinuous
#print axioms BTZQuotient.real_rates
#print axioms BTZQuotient.signed
#print axioms BTZQuotient.Radii.unique
#print axioms BTZQuotient.admissible_iff
#print axioms BTZQuotient.Radii.extreme
#print axioms BTZQuotient.Radii.massless
#print axioms BTZQuotient.outer_boundary
#print axioms BTZQuotient.Radii.roots
#print axioms BTZQuotient.nonsingular
#print axioms BTZQuotient.Radii.normal
#print axioms BTZQuotient.Radii.velocity
#print axioms BTZQuotient.Radii.acceleration
#print axioms BTZQuotient.helix_lift
#print axioms BTZQuotient.helix_tangent
#print axioms BTZQuotient.Radii.no_return
#print axioms BTZQuotient.Radii.trapped
#print axioms BTZQuotient.Radii.escape_iff
#print axioms BTZQuotient.rotating

-- 22c. horizon-temperature, constant equation of state and both horizon thresholds
#print axioms FlatExpansion.Solution.rate_law
#print axioms FlatExpansion.Solution.first_integral
#print axioms FlatExpansion.Solution.affine
#print axioms FlatExpansion.power_law
#print axioms FlatExpansion.fluid_solution
#print axioms FlatExpansion.radiation
#print axioms FlatExpansion.dust
#print axioms FlatExpansion.critical
#print axioms FlatExpansion.particle_iff
#print axioms FlatExpansion.past_unbounded
#print axioms FlatExpansion.fluid_horizons
#print axioms FlatExpansion.coasting
#print axioms FlatExpansion.negative_pressure_solution
#print axioms FlatExpansion.negative_pressure_horizons

-- 25. ads3-boundary-reconstruction
#print axioms AdSCylinder.invariant_iff
#print axioms AdSCylinder.correspondenceOnCylinder
#print axioms AdSCylinder.descent_iff
#print axioms AdSCylinder.waves
#print axioms AdSCylinder.stress_pull
#print axioms AdSCylinder.metric_pull
#print axioms AdSCylinder.field_equation
#print axioms AdSCylinder.boundary_law
#print axioms AdSCylinder.smooth_metric
#print axioms AdSCylinder.smooth_stress
#print axioms AdSCylinder.metric_unique
#print axioms AdSCylinder.stress_unique
#print axioms AdSCylinder.stressCorrespondence
#print axioms AdSCylinder.from_stress
#print axioms AdSCylinder.global_reconstruction
#print axioms AdSCylinder.read_limit
#print axioms AdSCylinder.metric_injective
#print axioms AdSCylinder.constant_unique
#print axioms AdSCylinder.constant_pullback
#print axioms AdSCylinder.charge_metric
#print axioms AdSCylinder.global_charges
#print axioms AdSCylinder.global_stress
#print axioms AdSCylinder.around
#print axioms AdSCylinder.normalized
#print axioms AdSCylinder.frame_change
#print axioms AdSCylinder.vacuum_pair
#print axioms AdSCylinder.vacuum_holonomy
#print axioms AdSCylinder.btz_holonomy
#print axioms AdSCylinder.btz_fibers
#print axioms AdSCylinder.btz_free
#print axioms AdSCylinder.distinguishes
#print axioms AdSCylinder.tr_strict
#print axioms AdSCylinder.tr_zero
#print axioms AdSCylinder.lift_unique
#print axioms AdSCylinder.recover

-- 26a. curved-spacetime-maxwell, smooth existence for symmetric systems
#print axioms Hyperbolic.commutator
#print axioms Hyperbolic.approximate
#print axioms Hyperbolic.mass_rate
#print axioms Hyperbolic.symmetric_pair
#print axioms Hyperbolic.stable
#print axioms Hyperbolic.uniform_energy
#print axioms Hyperbolic.recover
#print axioms Hyperbolic.uniform_points
#print axioms Hyperbolic.Refinement.converges
#print axioms Hyperbolic.Refinement.smooth_limit
#print axioms Hyperbolic.zero_data
#print axioms Hyperbolic.existence

-- 26b. curved-spacetime-maxwell, local comparison in a characteristic cone
#print axioms Hyperbolic.balance
#print axioms Hyperbolic.remainder_bound
#print axioms Hyperbolic.Cut.dissipative
#print axioms Hyperbolic.Cut.estimate
#print axioms Hyperbolic.weighted_rate
#print axioms Hyperbolic.Cut.zero
#print axioms Hyperbolic.NormalCone.cut
#print axioms Hyperbolic.Cut.compareOn
#print axioms Hyperbolic.solveOn

-- 26c. curved-spacetime-maxwell, global Cauchy evolution from local charts
#print axioms CauchyEvolution.Slicing.compact
#print axioms CauchyEvolution.Slicing.open_domain
#print axioms CauchyEvolution.Slicing.narrow
#print axioms CauchyEvolution.LocalComparison.global
#print axioms CauchyEvolution.Development.maximal
#print axioms CauchyEvolution.restart
#print axioms CauchyEvolution.maximal_global
#print axioms CauchyEvolution.cauchy
#print axioms CauchyEvolution.Chart.compare
#print axioms CauchyEvolution.Chart.start
#print axioms CauchyEvolution.Atlas.System.solve
#print axioms CauchyEvolution.Atlas.System.finite_speed

-- 26d. curved-spacetime-maxwell, Maxwell reduction and Gauss constraints
#print axioms CurvedMaxwell.inverse_metric
#print axioms CurvedMaxwell.volume
#print axioms CurvedMaxwell.positive
#print axioms CurvedMaxwell.speed_sq
#print axioms CurvedMaxwell.symbol_bound
#print axioms CurvedMaxwell.principal_bound
#print axioms CurvedMaxwell.Frame.causal
#print axioms CurvedMaxwell.Frame.smooth_operator
#print axioms CurvedMaxwell.Frame.evolution_iff
#print axioms CurvedMaxwell.Evolution.constraint
#print axioms CurvedMaxwell.Evolution.propagate

-- 26e. curved-spacetime-maxwell, four-dimensional field and gauge independence
#print axioms CurvedMaxwell.density_field
#print axioms CurvedMaxwell.reconstruct
#print axioms CurvedMaxwell.source_iff
#print axioms CurvedMaxwell.closed_iff
#print axioms CurvedMaxwell.gauge
#print axioms CurvedMaxwell.closed_curvature
#print axioms CurvedMaxwell.tensor_iff
#print axioms CurvedMaxwell.tensor_eq
#print axioms CurvedMaxwell.laws_iff
#print axioms CurvedMaxwell.covariant_exterior
#print axioms CurvedMaxwell.covariant_divergence
#print axioms CurvedMaxwell.covariant_laws

-- 26f. curved-spacetime-maxwell, covariance on spatial coordinate overlaps
#print axioms CurvedMaxwell.Frame.evolution_at
#print axioms CurvedMaxwell.curl_jac
#print axioms CurvedMaxwell.curl_pull
#print axioms CurvedMaxwell.time_pull
#print axioms CurvedMaxwell.metric_nonsingular
#print axioms CurvedMaxwell.gram_change
#print axioms CurvedMaxwell.field_change
#print axioms CurvedMaxwell.orientation_local
#print axioms CurvedMaxwell.naturality

-- 26g. curved-spacetime-maxwell, global well-posedness, constraints, gauge and finite speed
#print axioms CurvedMaxwell.Geometry.tensor_change
#print axioms CurvedMaxwell.Geometry.represents
#print axioms CurvedMaxwell.Geometry.solves
#print axioms CurvedMaxwell.Geometry.propagate
#print axioms CurvedMaxwell.Geometry.unique_solution
#print axioms CurvedMaxwell.Geometry.field_iff
#print axioms CurvedMaxwell.Geometry.unique_tensor
#print axioms CurvedMaxwell.Geometry.tensor_speed
#print axioms CurvedMaxwell.Geometry.constraints
#print axioms CurvedMaxwell.gauge_at
#print axioms CurvedMaxwell.Geometry.curved_spacetime_maxwell

-- 27. strong-cp, periodic Hamiltonian dynamics
#print axioms Autonomous.complete
#print axioms ThetaRotor.hamilton
#print axioms ThetaRotor.complete
#print axioms ThetaRotor.conserved
#print axioms ThetaRotor.periodic
#print axioms ThetaRotor.moving
#print axioms ThetaRotor.fixed

-- 28a. maxwell-geometric-optics, gauge-independent propagation and intensity
#print axioms FieldOptics.factor
#print axioms FieldOptics.gauge_iff
#print axioms FieldOptics.characteristic
#print axioms FieldOptics.transverse
#print axioms FieldOptics.correction
#print axioms FieldOptics.transport_mod
#print axioms FieldOptics.gauge_intensity
#print axioms FieldOptics.continuity
#print axioms FieldOptics.parallel_scale
#print axioms FieldOptics.parallel_gauge
#print axioms FieldOptics.null_stress
#print axioms FieldOptics.geometric_optics
#print axioms FieldOptics.smooth_optics

-- 28b. maxwell-geometric-optics, exact Maxwell residuals for smooth real quadratures
#print axioms FieldOptics.exterior_residual
#print axioms FieldOptics.current_residual
#print axioms FieldOptics.real_carrier
#print axioms MetricDeterminant.rate
#print axioms WKB.Chart.volume_rate
#print axioms WKB.Chart.packet_div
#print axioms WKB.Chart.packet_d

-- 28c. maxwell-geometric-optics, pointwise response of the exact evolution
#print axioms Hyperbolic.stable_zero
#print axioms Hyperbolic.local_stability
#print axioms WKB.energy_equation
#print axioms WKB.Chart.packet_defect
#print axioms WKB.exact_state

-- 28d. maxwell-geometric-optics, uniform local comparison with exact Maxwell fields
#print axioms WKB.jet_bound
#print axioms WKB.carrier_cap
#print axioms WKB.Chart.defect_bound
#print axioms WKB.component_bound
#print axioms WKB.Chart.restrict
#print axioms WKB.Chart.defect_at
#print axioms WKB.Chart.vacuum_on
#print axioms WKB.Chart.reached_normal
#print axioms WKB.Chart.comparison

-- 28e. maxwell-geometric-optics, the optical laws and first-omitted-order bound before the first caustic
#print axioms WKB.Chart.packet_tail
#print axioms WKB.Chart.first_omitted
#print axioms WKB.Chart.metric_pair
#print axioms WKB.Chart.lorentz
#print axioms WKB.Chart.time_regular
#print axioms WKB.Chart.leading
#print axioms WKB.Chart.screen_conn
#print axioms WKB.Chart.deviation
#print axioms WKB.Chart.first_cut
#print axioms WKB.Chart.before_caustic
#print axioms WKB.Chart.maxwell_geometric_optics
#print axioms WKB.Chart.cauchy_approximation

-- 29a. null-dust-vacuum-shift, solution sets at all counterterm orders
#print axioms VacuumShifts.constant_offset
#print axioms VacuumShifts.finite_shift
#print axioms VacuumShifts.solution_sets
#print axioms VacuumShifts.arbitrary_levels
#print axioms VacuumShifts.observable_range

-- 29b. null-dust-vacuum-shift, the pulse geometry and simultaneous limits
#print axioms VacuumPulse.solution
#print axioms VacuumPulse.total_mass
#print axioms VacuumEnergy.lorentzian
#print axioms VacuumShifts.radius_law
#print axioms VacuumShifts.clock_limit
#print axioms VacuumShifts.expansion_all
#print axioms VacuumShifts.exterior_shell
#print axioms VacuumShifts.empty_interior
#print axioms VacuumShifts.fixed_readings
#print axioms VacuumShifts.joint_limit
#print axioms VacuumShifts.simultaneous
#print axioms VacuumShifts.repeated_quartic
#print axioms VacuumShifts.null_dust_vacuum_shift

-- 30a. planck-scale-graviton-dispersion, the two transverse tensor helicities
#print axioms TensorWaves.tensor_iff
#print axioms TensorWaves.mode_norm
#print axioms TensorWaves.axial_rotation
#print axioms TensorWaves.independent
#print axioms TensorWaves.adapted
#print axioms TensorWaves.spin_two

-- 30b. planck-scale-graviton-dispersion, the Hamiltonian and sharp uniform dispersion estimate
#print axioms DispersiveWave.positive
#print axioms DispersiveWave.hamilton
#print axioms DispersiveWave.unique_frequency
#print axioms DispersiveWave.normal_energy
#print axioms DispersiveWave.motion
#print axioms DispersiveWave.amplitude_flow
#print axioms DispersiveWave.cutoff_iff
#print axioms DispersiveWave.exact_residual
#print axioms DispersiveWave.low_energy
#print axioms DispersiveWave.coefficient
#print axioms DispersiveWave.linear_limit
#print axioms DispersiveWave.remove_cutoff
#print axioms DispersiveWave.sharp

-- 30c. planck-scale-graviton-dispersion, symmetric Fock space and its maximal energy domain
#print axioms SymmetricPackets.pack_eq_iff
#print axioms SymmetricPackets.descend
#print axioms SymmetricPackets.square_sum
#print axioms SymmetricPackets.norm_vacuum
#print axioms SymmetricPackets.self_adjoint
#print axioms SymmetricPackets.domain_dense
#print axioms SymmetricPackets.domain
#print axioms SymmetricPackets.sector_energy
#print axioms SymmetricPackets.sector_action
#print axioms SymmetricPackets.vacuum_energy
#print axioms SymmetricPackets.vacuum_fixed
#print axioms SymmetricPackets.positive
#print axioms SymmetricPackets.schrodinger

-- 30d. planck-scale-graviton-dispersion, normalizable packets at every low momentum
#print axioms SymmetricPackets.measure_single
#print axioms SymmetricPackets.packet
#print axioms TensorWaves.quantum_nonneg
#print axioms TensorWaves.interior
#print axioms TensorWaves.window_measure
#print axioms TensorWaves.resolve

-- 30e. planck-scale-graviton-dispersion, the free tensor Hamiltonian and common low-energy interval
#print axioms TensorWaves.energy_formula
#print axioms TensorWaves.full_domain
#print axioms TensorWaves.phase_formula
#print axioms TensorWaves.dynamics
#print axioms TensorWaves.planck_scale_graviton_dispersion
