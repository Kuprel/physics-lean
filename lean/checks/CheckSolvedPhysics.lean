import math.AdSCharges
import math.BTZAction
import math.CPTAction
import math.CPTBoundary
import math.CPTCharge
import math.CPTJost
import math.CPTMass
import math.CoulombCancellation
import math.CoulombWork
import math.CylinderModes
import math.DetectorModes
import math.DistanceDuality
import math.GaussianCollapse
import math.Goldstone
import math.GoldstoneCurrent
import math.KMSFinite
import math.KMSPersistence
import math.MixedSpectrum
import math.PionMass
import math.PionWard
import math.PointStress
import math.QuadrupoleAverage
import math.QuadrupolePower
import math.QuadrupoleRadiation
import math.QuadrupoleSource
import math.SchwingerMoment
import math.UnruhDetector
import math.VertexContraction
import math.VertexParameters
import math.VertexPauli
import math.Virasoro
import math.WedgeEntropy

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

-- lorentz-force
#check PointStress.lorentz
#print axioms PointStress.lorentz
#check PointStress.orthogonal
#print axioms PointStress.orthogonal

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
