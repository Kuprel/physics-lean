import math.SingletFourPoint

set_option autoImplicit false
open Theory.SingletFour

open UnsolvedTargets.SingletProbe

example : wick 3 (fun _ _ => 1) = 10/3 := by
  rw [reduce]
  norm_num [free, cross]

example : wick 8 (fun _ _ => 1) = 5/2 := by
  rw [reduce]
  norm_num [free, cross]

#print axioms patterns
#print axioms left
#print axioms right
#print axioms direct
#print axioms exchanged
#print axioms mixed
#print axioms reduce
#print axioms coefficient
#print axioms solution
