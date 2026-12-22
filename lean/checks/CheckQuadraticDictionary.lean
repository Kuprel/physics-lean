import math.QuadraticDictionary
import math.CylinderPulses

set_option autoImplicit false
open Theory

open Theory.QuadraticWords Theory.Cylinder.Singlet
variable {N : ℕ} (h : 2 ≤ N) (p : Theory.Cylinder.Sphere)

#check QuadraticWords.unique_dictionary (positive h) Cylinder.Singlet.field
#check QuadraticWords.dictionary (positive h) stationary (ground_mode p)

#print axioms Theory.QuadraticWords.Model.unique_dictionary
#print axioms Theory.QuadraticWords.colour
#print axioms Theory.QuadraticWords.leftModel
#print axioms Theory.QuadraticWords.rightModel
#print axioms Theory.QuadraticWords.unique_dictionary
#print axioms Theory.QuadraticWords.dictionary
