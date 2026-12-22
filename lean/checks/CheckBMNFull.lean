import math.BMNFullObstruction

/-! # Taking the charge limit in the entire two-loop word space -/
namespace CheckBMNFull
set_option autoImplicit false
open Theory.PlaneWave Theory.PlaneWave.FullTrace Filter Topology

theorem same_ring :
    AtFixedCoupling 1 1 (-3/2) ∧
    Tendsto (fun J : ℕ => J*(quadratic J 1 1 - Comparison.leading 1 1)) atTop (𝓝 (-2)) := by
  constructor
  · rw [fixed_iff (by norm_num) one_isolated]
    norm_num [after]
  convert (first_rate 1).add (second_cancellation 1) using 2
  · unfold quadratic Comparison.leading
    ring
  · norm_num

#print axioms FullTrace.complete
#print axioms cosine_sum
#print axioms full_iff
#print axioms root_of_level
#print axioms level_of_root
#print axioms high_bound
#print axioms vanishing_average
#print axioms regular_eventually
#print axioms feedback_limit
#print axioms actual_rate
#print axioms full_level
#print axioms different_orders
#print axioms Cutoff.excluded
#print axioms incompatible
#print axioms first_countercheck
#print axioms same_ring

end CheckBMNFull
