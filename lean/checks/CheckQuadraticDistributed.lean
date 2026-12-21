import math.QuadraticDistributed
import math.CylinderPulses

set_option autoImplicit false
open Theory

open Theory.QuadraticWords Theory.Cylinder.Singlet MeasureTheory
variable {N : ℕ} (a : 2 ≤ N)
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure Y) [IsProbabilityMeasure μ]

#check QuadraticWords.distributed_dictionary (positive a) stationary μ
#check QuadraticWords.unique_distributed (positive a) μ Cylinder.Singlet.field
#check QuadraticWords.full_transport (positive a) stationary μ

#print axioms Theory.QuadraticWords.Profile
#print axioms Theory.QuadraticWords.Profile.covers
#print axioms Theory.QuadraticWords.Profile.cost_bound
#print axioms Theory.QuadraticWords.Profile.static
#print axioms Theory.QuadraticWords.Profile.moving_packets
#print axioms Theory.QuadraticWords.Profile.interaction
#print axioms Theory.QuadraticWords.Model.interaction_identity
#print axioms Theory.QuadraticWords.Model.inactive
#print axioms Theory.QuadraticWords.Model.fixed_window
#print axioms Theory.QuadraticWords.Density.constantPair
#print axioms Theory.QuadraticWords.FieldTest
#print axioms Theory.QuadraticWords.inverseTest
#print axioms Theory.QuadraticWords.Model.observeField
#print axioms Theory.QuadraticWords.Model.pairedField
#print axioms Theory.QuadraticWords.Model.transportField
#print axioms Theory.QuadraticWords.Model.constant_derivative
#print axioms Theory.QuadraticWords.Model.missesField
#print axioms Theory.QuadraticWords.Model.cyclicField
#print axioms Theory.QuadraticWords.Model.continuumScatter
#print axioms Theory.QuadraticWords.Model.continuumWindow
#print axioms Theory.QuadraticWords.Model.continuumRemote
#print axioms Theory.QuadraticWords.Model.continuumResponse
#print axioms Theory.QuadraticWords.Model.continuumZero
#print axioms Theory.QuadraticWords.Model.scattering_transform
#print axioms Theory.QuadraticWords.Model.same_signal
#print axioms Theory.QuadraticWords.Model.sample_signal
#print axioms Theory.QuadraticWords.distributed_dictionary
#print axioms Theory.QuadraticWords.unique_distributed
#print axioms Theory.QuadraticWords.full_transport
