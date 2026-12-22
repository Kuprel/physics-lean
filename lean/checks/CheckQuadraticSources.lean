import math.QuadraticSources
import math.CylinderPulses

set_option autoImplicit false
open Theory

open Theory.QuadraticWords Theory.Cylinder.Singlet
variable {N : ℕ} (h : 2 ≤ N)

#check QuadraticWords.driven_dictionary (positive h) stationary
#check QuadraticWords.equivalence (positive h) stationary

#print axioms Theory.QuadraticWords.Pulse
#print axioms Theory.QuadraticWords.compact_size
#print axioms Theory.QuadraticWords.moving
#print axioms Theory.QuadraticWords.Pulse.path
#print axioms Theory.QuadraticWords.dead
#print axioms Theory.QuadraticWords.Pulse.off
#print axioms Theory.QuadraticWords.move_prepend
#print axioms Theory.QuadraticWords.turn_create
#print axioms Theory.QuadraticWords.turn_remove
#print axioms Theory.QuadraticWords.turn_field
#print axioms Theory.QuadraticWords.Pulse.interaction
#print axioms Theory.QuadraticWords.Model.still
#print axioms Theory.QuadraticWords.Model.stabilizes
#print axioms Theory.QuadraticWords.Model.scatter
#print axioms Theory.QuadraticWords.Model.at_radius
#print axioms Theory.QuadraticWords.Model.remote
#print axioms Theory.QuadraticWords.Model.response
#print axioms Theory.QuadraticWords.Model.normalized
#print axioms Theory.QuadraticWords.Model.scattering
#print axioms Theory.QuadraticWords.Model.same_response
#print axioms Theory.QuadraticWords.driven_dictionary
#print axioms Theory.QuadraticWords.vacuum_response
#print axioms Theory.QuadraticWords.equivalence
