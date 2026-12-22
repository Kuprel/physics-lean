import math.BilocalDynamics
import math.CylinderSinglet

set_option autoImplicit false
open Theory

open PairRemoval

-- Specialize the full dynamical theorem at the cylinder rank and mode family.
section
variable {N : ℕ} (h : 2 ≤ N)
#check dynamics (Cylinder.Singlet.positive h) Cylinder.Singlet.stationary
end

#print axioms Theory.PairRemoval.kernel
#print axioms Theory.PairRemoval.Realizes
#print axioms Theory.PairRemoval.realize_space
#print axioms Theory.PairRemoval.peel_kernel
#print axioms Theory.PairRemoval.packed
#print axioms Theory.PairRemoval.realize_collective
#print axioms Theory.PairRemoval.realize_boundary
#print axioms Theory.PairRemoval.prepend
#print axioms Theory.PairRemoval.create
#print axioms Theory.PairRemoval.tip
#print axioms Theory.PairRemoval.erasePair
#print axioms Theory.PairRemoval.annihilate
#print axioms Theory.PairRemoval.test_equal
#print axioms Theory.PairRemoval.test_other
#print axioms Theory.PairRemoval.test
#print axioms Theory.PairRemoval.in_span
#print axioms Theory.PairRemoval.create_map
#print axioms Theory.PairRemoval.annihilate_map
#print axioms Theory.PairRemoval.raising
#print axioms Theory.PairRemoval.lowering
#print axioms Theory.PairRemoval.Acts
#print axioms Theory.PairRemoval.Ladders
#print axioms Theory.PairRemoval.Both
#print axioms Theory.PairRemoval.acts
#print axioms Theory.PairRemoval.ladders
#print axioms Theory.PairRemoval.Intertwines
#print axioms Theory.PairRemoval.transport_pair
#print axioms Theory.PairRemoval.all_pairs
#print axioms Theory.PairRemoval.dynamics
