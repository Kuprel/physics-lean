import math.AdSBoundaryModes
import math.AdSCharges
import math.AdSLog
import physics.AdSRobin
import math.AdSStability
import math.AxialChecks
import math.BTZAction
import physics.CPTAction
import physics.CPTBoundary
import physics.CPTCharge
import physics.CPTJost
import physics.CPTMass
import math.CoulombCancellation
import math.CoulombReversal
import math.CoulombWork
import math.CylinderModes
import math.DetectorKMS
import math.DetectorModes
import math.DistanceDuality
import math.DoubletAnomaly
import math.FilteredScattering
import physics.GaussianCollapse
import math.Goldstone
import math.GoldstoneCurrent
import math.GravityMatching
import math.HiggsScalar
import math.KMSFinite
import math.KMSPersistence
import math.MixedSpectrum
import math.MuonWidth
import math.NeutrinoResonance
import math.PionMass
import math.PionPhotons
import math.PionWard
import math.PoincareGenerators
import math.PointStress
import math.PointStressTests
import physics.QuadrupoleAverage
import physics.QuadrupolePower
import math.QuadrupoleRadiation
import math.QuadrupoleSource
import math.QuarkDegeneracy
import math.RuelleKernels
import math.SchwingerMoment
import math.UnruhDetector
import math.VertexContraction
import math.VertexParameters
import math.VertexPauli
import math.Virasoro
import math.WedgeEntropy
import math.WeinbergVariation
import physics.RiemannCounterterm

/-!
# Principal results of the physics queue

Check the statements and the logical axioms of each archived derivation.
The physical hypotheses remain visible in the printed types.
-/
open Theory

-- geodesic-motion
#check DistanceDuality.distances
#print axioms DistanceDuality.distances

-- one-photon-coulomb-law
#check CoulombProfiles.subtraction
#print axioms CoulombProfiles.subtraction
#check CoulombProfiles.convergence
#print axioms CoulombProfiles.convergence
#check CoulombProfiles.work
#print axioms CoulombProfiles.work
#check CoulombProfiles.one_sign
#print axioms CoulombProfiles.one_sign
#check CoulombProfiles.Cancellation.counterexample
#print axioms CoulombProfiles.Cancellation.counterexample
#check CoulombProfiles.Cancellation.joint_counterexample
#print axioms CoulombProfiles.Cancellation.joint_counterexample

-- lorentz-force
#check PointStress.lorentz
#print axioms PointStress.lorentz
#check PointStress.orthogonal
#print axioms PointStress.orthogonal
#check PointStress.equivalent
#print axioms PointStress.equivalent
#check PointStress.smooth_lorentz
#print axioms PointStress.smooth_lorentz

-- gravitational-resolution-limit
#check GaussianRadii.transform
#print axioms GaussianRadii.transform
#check GaussianRadii.radial
#print axioms GaussianRadii.radial
#check GaussianRadii.normalized
#print axioms GaussianRadii.normalized
#check GaussianRadii.resolution
#print axioms GaussianRadii.resolution
#check GaussianRadii.root
#print axioms GaussianRadii.root
#check GaussianRadii.maximum
#print axioms GaussianRadii.maximum
#check GaussianCollapse.compactness
#print axioms GaussianCollapse.compactness
#check GaussianCollapse.threshold
#print axioms GaussianCollapse.threshold
#check GaussianCollapse.marginal
#print axioms GaussianCollapse.marginal
#check GaussianCollapse.resolution_floor
#print axioms GaussianCollapse.resolution_floor

-- hawking-page-transition
#check BTZAction.torus
#print axioms BTZAction.torus
#check BTZAction.cancel
#print axioms BTZAction.cancel
#check BTZAction.action_limit
#print axioms BTZAction.action_limit
#check BTZAction.free_energy
#print axioms BTZAction.free_energy
#check BTZ.hawking_page
#print axioms BTZ.hawking_page
#check BTZAction.latent_heat
#print axioms BTZAction.latent_heat

-- bekenstein-bound
#check WedgeEntropy.positive
#print axioms WedgeEntropy.positive
#check WedgeEntropy.bound
#print axioms WedgeEntropy.bound
#check WedgeEntropy.regulators
#print axioms WedgeEntropy.regulators
#check WedgeEntropy.size_energy
#print axioms WedgeEntropy.size_energy

-- light-and-gravity-wave-speed
#check QuadrupoleSource.free_fall
#print axioms QuadrupoleSource.free_fall
#check QuadrupoleSource.strain
#print axioms QuadrupoleSource.strain
#check QuadrupoleSource.Source.acceleration
#print axioms QuadrupoleSource.Source.acceleration
#check QuadrupoleSource.Source.far_zone
#print axioms QuadrupoleSource.Source.far_zone
#check QuadrupoleAverage.angular
#print axioms QuadrupoleAverage.angular
#check QuadrupoleSource.Source.wave_rate
#print axioms QuadrupoleSource.Source.wave_rate
#check QuadrupoleSource.Source.radiation
#print axioms QuadrupoleSource.Source.radiation
#check QuadrupoleSource.Source.mean_power
#print axioms QuadrupoleSource.Source.mean_power

-- kms-boundary-condition
#check KMSFinite.physical
#print axioms KMSFinite.physical
#check KMSFinite.iff_gibbs
#print axioms KMSFinite.iff_gibbs
#check KMSLimit.local_limit
#print axioms KMSLimit.local_limit
#check KMSLimit.persistence
#print axioms KMSLimit.persistence
#check DetectorSpectrum.modes
#print axioms DetectorSpectrum.modes
#check DetectorSpectrum.inertial_pair
#print axioms DetectorSpectrum.inertial_pair
#check DetectorSpectrum.switched
#print axioms DetectorSpectrum.switched
#check SwitchedDetector.long_time
#print axioms SwitchedDetector.long_time
#check SwitchedDetector.accelerated
#print axioms SwitchedDetector.accelerated
#check SwitchedDetector.inertial_limit
#print axioms SwitchedDetector.inertial_limit
#check DetectorKMS.balance_iff
#print axioms DetectorKMS.balance_iff
#check DetectorKMS.limit
#print axioms DetectorKMS.limit
#check DetectorKMS.thermal_filter
#print axioms DetectorKMS.thermal_filter
#check DetectorKMS.accelerated
#print axioms DetectorKMS.accelerated
#check DetectorKMS.inertial
#print axioms DetectorKMS.inertial

-- higgs-potential
#check MixedSpectrum.translation
#print axioms MixedSpectrum.translation
#check Goldstone.longitudinal
#print axioms Goldstone.longitudinal
#check Goldstone.transverse
#print axioms Goldstone.transverse
#check Goldstone.projected
#print axioms Goldstone.projected
#check Goldstone.saturation
#print axioms Goldstone.saturation
#check Goldstone.goldstone
#print axioms Goldstone.goldstone
#check Goldstone.gauge
#print axioms Goldstone.gauge

-- free-spin-statistics
#check CPT.Continuation.analytic_cpt
#print axioms CPT.Continuation.analytic_cpt
#check CPT.Boundary.cpt
#print axioms CPT.Boundary.cpt
#check CPT.Wightman.cpt
#print axioms CPT.Wightman.cpt
#check CPT.Wightman.fixes_vacuum
#print axioms CPT.Wightman.fixes_vacuum
#check CPT.Wightman.dense_domain
#print axioms CPT.Wightman.dense_domain
#check CPT.Wightman.functional
#print axioms CPT.Wightman.functional
#check CPT.Wightman.field
#print axioms CPT.Wightman.field
#check CPT.Wightman.momentum
#print axioms CPT.Wightman.momentum
#check CPT.Wightman.mass
#print axioms CPT.Wightman.mass
#check CPT.Wightman.charge
#print axioms CPT.Wightman.charge
#check CPT.Wightman.opposite
#print axioms CPT.Wightman.opposite

-- electron-g-factor
#check FormFactor.Loop.contraction
#print axioms FormFactor.Loop.contraction
#check FormFactor.Loop.pauli_coefficient
#print axioms FormFactor.Loop.pauli_coefficient
#check FormFactor.Loop.triangle
#print axioms FormFactor.Loop.triangle
#check FormFactor.Loop.complete_square
#print axioms FormFactor.Loop.complete_square
#check FormFactor.Loop.wick
#print axioms FormFactor.Loop.wick
#check FormFactor.Loop.remove_regulator
#print axioms FormFactor.Loop.remove_regulator
#check FormFactor.Loop.g_minus_two
#print axioms FormFactor.Loop.g_minus_two

-- brown-henneaux-central-charge
#check CylinderModes.integrable
#print axioms CylinderModes.integrable
#check CylinderModes.virasoro
#print axioms CylinderModes.virasoro
#check CylinderModes.jacobi
#print axioms CylinderModes.jacobi
#check CylinderModes.standard
#print axioms CylinderModes.standard
#check CylinderModes.commuting
#print axioms CylinderModes.commuting
#check CylinderModes.brown_henneaux
#print axioms CylinderModes.brown_henneaux
#check CylinderModes.vacuum_modes
#print axioms CylinderModes.vacuum_modes

-- colour-singlet-charges
#check Pion.divergence
#print axioms Pion.divergence
#check Pion.contact
#print axioms Pion.contact
#check Pion.Data.pcac
#print axioms Pion.Data.pcac
#check Pion.Data.exact_identity
#print axioms Pion.Data.exact_identity
#check Pion.suppressed
#print axioms Pion.suppressed
#check Pion.ratio
#print axioms Pion.ratio
#check Pion.gmor
#print axioms Pion.gmor

-- collider-gravity-bound
#check GravityCut.helicities
#print axioms GravityCut.helicities
#check GravityCut.finite_part
#print axioms GravityCut.finite_part
#check LogarithmicPole.rescale
#print axioms LogarithmicPole.rescale
#check GravityCut.quantum_newton
#print axioms GravityCut.quantum_newton
#check GravitonBox.finite
#print axioms GravitonBox.finite
#check GravitonTrace.numerator
#print axioms GravitonTrace.numerator
#check GravityPhase.phase_eval
#print axioms GravityPhase.phase_eval
#check GravityPhase.three_channels
#print axioms GravityPhase.three_channels
#check GravityPhase.pole
#print axioms GravityPhase.pole
#check GravityPhase.required
#print axioms GravityPhase.required
#check GravityPhase.no_lower_orders
#print axioms GravityPhase.no_lower_orders

-- particle-hilbert-spaces
#check Ruelle.Regular.probes
#print axioms Ruelle.Regular.probes
#check Ruelle.Isolated.energy_gap
#print axioms Ruelle.Isolated.energy_gap
#check Ruelle.Packets.scattering_limit
#print axioms Ruelle.Packets.scattering_limit
#check Ruelle.Packets.gram
#print axioms Ruelle.Packets.gram
#check Ruelle.Bands.bose_total
#print axioms Ruelle.Bands.bose_total
#check Ruelle.scattering
#print axioms Ruelle.scattering
#check Ruelle.Smearing.localized
#print axioms Ruelle.Smearing.localized
#check Ruelle.Smearing.differentiate
#print axioms Ruelle.Smearing.differentiate
#check Ruelle.Smearing.Kernels.scattering
#print axioms Ruelle.Smearing.Kernels.scattering
#check PoincareDomain.smooth_orbit
#print axioms PoincareDomain.smooth_orbit
#check PoincareDomain.dense
#print axioms PoincareDomain.dense
#check PoincareDomain.commutators
#print axioms PoincareDomain.commutators
#check PoincareDomain.vector
#print axioms PoincareDomain.vector
#check PoincareDomain.sharp
#print axioms PoincareDomain.sharp
#check PoincareDomain.poincare
#print axioms PoincareDomain.poincare

-- ads-scalar-modes
#check AdSScalar.mass_dimension
#print axioms AdSScalar.mass_dimension
#check AdSScalar.boundary_dimension
#print axioms AdSScalar.boundary_dimension
#check AdSScalar.threshold_log
#print axioms AdSScalar.threshold_log
#check AdSFlux.standard_source
#print axioms AdSFlux.standard_source
#check AdSFlux.scale_bulk
#print axioms AdSFlux.scale_bulk
#check AdSFlux.scale_pair
#print axioms AdSFlux.scale_pair
#check AdSFlux.log_source
#print axioms AdSFlux.log_source
#check AdSNormal.mode_optical
#print axioms AdSNormal.mode_optical
#check AdSNormal.mode_boundary
#print axioms AdSNormal.mode_boundary
#check AdSNormal.two_falloffs
#print axioms AdSNormal.two_falloffs
#check AdSNormal.basis_eq
#print axioms AdSNormal.basis_eq
#check AdSNormal.extends_radial
#print axioms AdSNormal.extends_radial
#check AdSNormal.stable
#print axioms AdSNormal.stable
#check AdSNormal.standard
#print axioms AdSNormal.standard
#check AdSNormal.conserved
#print axioms AdSNormal.conserved
#check AdSNormal.Robin.reflecting
#print axioms AdSNormal.Robin.reflecting
#check AdSNormal.Robin.finite_norm
#print axioms AdSNormal.Robin.finite_norm
#check AdSNormal.Robin.unstable
#print axioms AdSNormal.Robin.unstable
#check AdSNormal.trace_orthonormal
#print axioms AdSNormal.trace_orthonormal
#check AdSNormal.reconstruct_bulk
#print axioms AdSNormal.reconstruct_bulk
#check AdSSmearing.kernel
#print axioms AdSSmearing.kernel

-- gauge-anomaly-cancellation
#check Axial.square
#print axioms Axial.square
#check Axial.covariance
#print axioms Axial.covariance
#check Axial.grade_square
#print axioms Axial.grade_square
#check Axial.normalize
#print axioms Axial.normalize
#check Axial.Heat.local_index
#print axioms Axial.Heat.local_index
#check Axial.action_variation
#print axioms Axial.action_variation
#check Axial.vector_exact
#print axioms Axial.vector_exact
#check Axial.abj
#print axioms Axial.abj
#check Axial.landau
#print axioms Axial.landau
#check Axial.ward_tensor
#print axioms Axial.ward_tensor
#check Axial.neutral_pion
#print axioms Axial.neutral_pion
#check Axial.pion_amplitude
#print axioms Axial.pion_amplitude
#check Doublet.ZeroMode.square
#print axioms Doublet.ZeroMode.square
#check Doublet.ZeroMode.unique
#print axioms Doublet.ZeroMode.unique
#check Doublet.in_kernel
#print axioms Doublet.in_kernel
#check Doublet.dimension
#print axioms Doublet.dimension
#check Doublet.involution
#print axioms Doublet.involution
#check Doublet.sign
#print axioms Doublet.sign
#check Doublet.odd_obstruction
#print axioms Doublet.odd_obstruction
#check Doublet.invariant_iff
#print axioms Doublet.invariant_iff
#check Doublet.family_cancels
#print axioms Doublet.family_cancels

-- leading-gravity-matter-action
#check Weinberg.Content.classify
#print axioms Weinberg.Content.classify
#check Weinberg.Content.lower_bound
#print axioms Weinberg.Content.lower_bound
#check Weinberg.Content.sharp
#print axioms Weinberg.Content.sharp
#check Weinberg.invariant
#print axioms Weinberg.invariant
#check Weinberg.nonzero
#print axioms Weinberg.nonzero
#check Weinberg.equation
#print axioms Weinberg.equation
#check Weinberg.matching
#print axioms Weinberg.matching
#check Weinberg.mass
#print axioms Weinberg.mass
#check Weinberg.vacuum
#print axioms Weinberg.vacuum
#check MassBlocks.orbit
#print axioms MassBlocks.orbit
#check MassBlocks.sweep
#print axioms MassBlocks.sweep
#check MassBlocks.one_block
#print axioms MassBlocks.one_block
#check MassBlocks.two_blocks
#print axioms MassBlocks.two_blocks
#check MassBlocks.all_equal
#print axioms MassBlocks.all_equal
#check MassBlocks.realize
#print axioms MassBlocks.realize
#check QuarkChart.covers
#print axioms QuarkChart.covers
#check QuarkChart.four_parameters
#print axioms QuarkChart.four_parameters
#check QuarkChart.two_parameters
#print axioms QuarkChart.two_parameters
#check QuarkChart.one_parameter
#print axioms QuarkChart.one_parameter
#check MuonDecay.charged
#print axioms MuonDecay.charged
#check MuonDecay.inverse
#print axioms MuonDecay.inverse
#check MuonDecay.matching
#print axioms MuonDecay.matching
#check MuonDecay.from_vev
#print axioms MuonDecay.from_vev
#check MuonDecay.low_energy
#print axioms MuonDecay.low_energy
#check MuonDecay.fierz
#print axioms MuonDecay.fierz
#check MuonDecay.spin_sum
#print axioms MuonDecay.spin_sum
#check MuonDecay.invariant
#print axioms MuonDecay.invariant
#check MuonDecay.transform
#print axioms MuonDecay.transform
#check MuonDecay.phase_space
#print axioms MuonDecay.phase_space
#check MuonDecay.rate
#print axioms MuonDecay.rate
#check HiggsOrbit.unitary_gauge
#print axioms HiggsOrbit.unitary_gauge
#check WeakDoublet.stabilizer
#print axioms WeakDoublet.stabilizer
#check HiggsOrbit.vacuum_minimum
#print axioms HiggsOrbit.vacuum_minimum
#check HiggsOrbit.tangent
#print axioms HiggsOrbit.tangent
#check HiggsOrbit.physical
#print axioms HiggsOrbit.physical
#check HiggsOrbit.mass_sq
#print axioms HiggsOrbit.mass_sq
#check HiggsOrbit.expansion
#print axioms HiggsOrbit.expansion
#check Neutrino.solution
#print axioms Neutrino.solution
#check Neutrino.unique
#print axioms Neutrino.unique
#check Neutrino.oscillation
#print axioms Neutrino.oscillation
#check Neutrino.error
#print axioms Neutrino.error
#check Neutrino.relativistic
#print axioms Neutrino.relativistic
#check Neutrino.rephased
#print axioms Neutrino.rephased
#check Neutrino.conversion
#print axioms Neutrino.conversion
#check Neutrino.from_exchange
#print axioms Neutrino.from_exchange
#check Neutrino.density_probability
#print axioms Neutrino.density_probability
#check Neutrino.maximum
#print axioms Neutrino.maximum
#check Neutrino.uncoupled
#print axioms Neutrino.uncoupled
#check Neutrino.resonance
#print axioms Neutrino.resonance
#check Neutrino.msw
#print axioms Neutrino.msw
