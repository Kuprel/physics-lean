import math.SingletFamilies
import math.CylinderSinglet

set_option autoImplicit false
open Theory Theory.SingletFamilies Theory.PacketFamily Theory.HamiltonianDictionary

#print axioms matching
#print axioms boundary_inner
#print axioms vacuum
#print axioms stationary_boundary
#print axioms stationary_collective
#print axioms normalized_vacuum
#print axioms Theory.SingletFamilies.unitary
#print axioms dictionary

open Theory.Cylinder.Singlet (field stationary Point) in
theorem cylinder_bilocal_dictionary (N : ℕ) :
    let D := N^2-1
    UnsolvedTargets.duality (state (collective D field) vac) (state (boundary D field) vac)
      (action (flow (stationary_collective D stationary))) (action (flow (stationary_boundary D stationary)))
      (fun i => transition (collective D field) i) (fun i => transition (boundary D field) i)
      (amplitude (stationary_collective D stationary) vac)
      (amplitude (stationary_boundary D stationary) vac) :=
  dictionary _ stationary

#print axioms cylinder_bilocal_dictionary
