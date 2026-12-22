import math.AdSKleinGordon

set_option autoImplicit false

open Theory.AdSFive Theory.AdSNormal Theory.Cylinder

example (n l : ℕ) : kg 0 n l = 1 := bf_norm n l

example : kg 1 1 2 = 1/10 := by
  have e := kg_factor 1 1 2
  norm_num [radialFactor, Nat.choose] at e
  linarith

example : kg 2 2 1 = 1/90 := by
  have e := kg_factor 2 2 1
  norm_num [radialFactor, Nat.choose] at e
  linarith

example : level 2 2 1 = 180 := by decide

#print axioms lower_poly
#print axioms jacobiMass_succ
#print axioms radialFactor_step
#print axioms jacobiMass_zero
#print axioms jacobiMass_formula
#print axioms wave_equation
#print axioms wave_boundary
#print axioms wave_normalizable
#print axioms overlap
#print axioms kg_factor
#print axioms kg_pos
#print axioms bf_norm
#print axioms raw_step
#print axioms raw_diagonal
#print axioms match_level
