import math.WallDifferences

/-!
# A uniform bound for a second difference

A difference with spacing W is a sum of W unit differences.
Applying this in both variables costs a factor of W squared.
-/
namespace Theory.WallDifferences
noncomputable section
set_option autoImplicit false

open Finset

variable {g : ℕ → ℝ} {L W K N : ℕ} {S : ℝ}

theorem long_cross {A B : ℝ} (L W i : ℕ) (q : ∀ j, A*cross g 1 W j ≤ B) :
    A*cross g L W i ≤ L*B := by
  have e := sum_le_sum (s:=range L) (fun j _ => q (i+j))
  rwa [← mul_sum,every_step,sum_const,card_range,nsmul_eq_mul] at e

theorem double_cross {B : ℝ} (w : 0 < W)
    (q : ∀ j, 2*(W:ℝ)^2*cross g 1 1 j ≤ B) :
    2*cross g W W 0 ≤ B := by
  have t := long_cross W W 0 (fun j => (show
      2*(W:ℝ)^2*cross g 1 W j ≤ W*B by rw [swap]; exact long_cross W 1 j q))
  apply le_of_mul_le_mul_left _ (show 0 < (W:ℝ)^2 by positivity)
  linarith only [t]

end
end Theory.WallDifferences
