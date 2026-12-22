import math.CylinderPowers

set_option autoImplicit false
open Theory.Cylinder
open scoped InnerProductSpace

example (s t : Site) :
    ⟪interior 0 (some s),interior 0 (some t)⟫_ℂ =
      ⟪composite 2 s, composite 2 t⟫_ℂ :=
  matched 0 (some s) (some t)

#print axioms project
#print axioms addition
#print axioms axis_inner
#print axioms axis_orthonormal
#print axioms strength_primary
#print axioms free_reduced
#print axioms bulk_reduced
#print axioms packet_mem
#print axioms free_inner
#print axioms bulk_inner
#print axioms power_at
#print axioms power_exchange
#print axioms power_inner
#print axioms composite_inner
#print axioms empty_norm
#print axioms empty_orthogonal
#print axioms interior_gram
#print axioms boundary_gram
#print axioms matched

