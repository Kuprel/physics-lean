import math.CylinderGeometry

set_option autoImplicit false
open Theory Theory.Cylinder

example (p : ℕ) (r s : Radius) (x y : Sphere) :
    recover (p+2) (boundaryModel.compareAt p r s x y) = dist (point r x) (point s y) :=
  boundaryModel.reconstruct p r s x y

#print axioms Rapidity.frame_inner
#print axioms Rapidity.pairing_ge
#print axioms Rapidity.pairing_eq_one
#print axioms Rapidity.triangle
#print axioms Rapidity.cosh_dist
#print axioms Rapidity.flip_twice
#print axioms Rapidity.orthogonal_match
#print axioms Rapidity.rigid
#print axioms unitVector_norm
#print axioms born_eq
#print axioms born_range
#print axioms Model.packet_inner
#print axioms Model.packet_norm
#print axioms Model.normalized
#print axioms Model.born_real
#print axioms base_ge
#print axioms on_ads
#print axioms cover
#print axioms point_pairing
#print axioms cosh_slice
#print axioms root_law
#print axioms Model.slice_probability
#print axioms Model.reconstruct
#print axioms line_dist
#print axioms line_onto
#print axioms geodesic
#print axioms geometry_iff
