import math.WilsonRates
import physics.WilsonBootstrap

/-!
# Rates from rational grids and competing exponentials

Dyadic testing on grids of spacing 2k/t gives a dense set of positive
rates. Comparing exponential estimates in opposite directions then
bounds the scale of any successful doubling test from below.
-/

set_option autoImplicit false

namespace Theory.WilsonDyadic
noncomputable section
open Set Real Filter Topology

open WilsonBootstrap

/-- If the two bounds hold on a box, a successful starting size cannot
be too small. Sizes above the box itself need no estimate. -/
theorem lower_size {n q D P : ℕ+} {R : ℝ} (r : 0 < R) (p : 2 ≤ P.val)
    (e : 2*q.val = P.val*D.val)
    (b : n ≤ q → exp (-(2*R)*P.val) < exp (-exponent*q.val/(2*n.val))) :
    min 1 (exponent / (8*R)) * D.val < (n.val:ℝ) := by
  have np : (0:ℝ) < n.val := by exact_mod_cast n.pos
  have dp : (0:ℝ) < D.val := by exact_mod_cast D.pos
  by_cases h : n ≤ q
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) dp.le)
    have v := (lt_div_iff₀ (by positivity)).mp (exp_lt_exp.mp (b h))
    have u : 2*(q.val:ℝ) = P.val*D.val := by exact_mod_cast e
    have z : 0 < (P.val:ℝ) := by exact_mod_cast P.pos
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ z.le
    linarith only [v,congrArg (exponent * ·) u]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) dp.le)
    rw [one_mul]
    have v := Nat.mul_le_mul_right D.val p
    change ¬ n.val ≤ q.val at h
    exact_mod_cast (show D.val < n.val by omega)

end
end Theory.WilsonDyadic
