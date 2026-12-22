import math.ScalarOptimum

set_option autoImplicit false
open Theory.ScalarSeparation

open UnsolvedTargets.ScalarProbe

example : signal 3 1 1 = 1/64 ∧ signal 3 1 (1/2) = 64/729 := by
  norm_num [signal]

#print axioms radius_pos
#print axioms reference
#print axioms radius_unique
#print axioms power_ratio
#print axioms chord
#print axioms compare
#print axioms ordered
#print axioms ordered_le
#print axioms possible
#print axioms necessary
#print axioms threshold
#print axioms rate
#print axioms log_speed
#print axioms log_rate
#print axioms single_decay
#print axioms between
#print axioms gap_derivative
#print axioms no_tie
#print axioms optimum
#print axioms solution
