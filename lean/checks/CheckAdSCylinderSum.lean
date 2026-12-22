import math.AdSCylinderSum

set_option autoImplicit false
open Theory.AdSFive Theory.Cylinder

example {q : ℂ} (h : ‖q‖ < 1) :
    response 0 q (-1) = (q / (1+q)^2)^2 := by
  rw [cylinder_equality 0 h (by norm_num)]
  norm_num
  rw [show 1+2*q+q^2 = (1+q)^2 by ring]

example {q : ℂ} (h : ‖q‖ < 1) :
    response 2 q 1 = (q / (1-q)^2)^4 := by
  rw [cylinder_equality 2 h (by norm_num)]
  norm_num
  rw [show 1-2*q+q^2 = (1-q)^2 by ring]

example : strength 2 2 1 = 30 := by
  have e := strength_level 2 2 1
  norm_num [level, bin, Nat.choose] at e
  linarith

#print axioms kernel_product
#print axioms monomial_sum
#print axioms kernel_series
#print axioms zonal_pole
#print axioms character_angle
#print axioms roots
#print axioms free_series
#print axioms twoPoint_series
#print axioms primary_kg
#print axioms strength_pos
#print axioms strength_level
#print axioms hasSum_response
#print axioms cylinder_equality
#print axioms coincident
