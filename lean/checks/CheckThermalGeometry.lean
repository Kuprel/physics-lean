import math.ThermalCoarse
import math.ThermalPhase
import math.ThermalEinstein

/-! # Circle dynamics, reconstruction and its loss of information -/
namespace CheckThermalGeometry
set_option autoImplicit false
open Theory.ThermalCircle

#print axioms Wave.schrodinger
#print axioms Wave.unitary
#print axioms Wave.split_derivative
#print axioms Wave.transport
#print axioms Wave.avg_stress
#print axioms Wave.reconstruct
#print axioms Wave.eigen_metric
#print axioms Wave.consistency
#print axioms Wave.quadratic_fails
#print axioms Wave.contrast
#print axioms Frame.unique
#print axioms Frame.alignment
#print axioms LinearFlow.complete
#print axioms Frame.transport
#print axioms Frame.pullback
#print axioms Frame.construction
#print axioms generated
#print axioms stationary_iff
#print axioms Orbit.indistinguishable
#print axioms Orbit.centered
#print axioms Orbit.causal
#print axioms Orbit.fastest
#print axioms Orbit.quarter
#print axioms Orbit.heat

end CheckThermalGeometry
