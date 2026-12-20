import math.DropletRates
import Mathlib.Tactic.GCongr

/-!
# Height-dependent bounds uniform over the entire plane

The first derivatives cost one extra inverse power of the height.
Second derivatives cost two. These constants work for signed and
complex densities as well as positive data.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false

variable (a b : ℝ) {y : ℝ} (hy : 0 < y)

theorem vertical_le (a b y : ℝ) : y^2 ≤ den a b y := by
  unfold den; exact le_add_of_nonneg_left (by positivity)

theorem horizontal_le (a b y : ℝ) : a^2 ≤ den a b y := by
  unfold den; linarith [sq_nonneg b, sq_nonneg y]

theorem cross_le (a b y : ℝ) : y * |a| ≤ den a b y := by
  unfold den; nlinarith [sq_nonneg (y-|a|), sq_abs a, sq_nonneg b, sq_nonneg a, sq_nonneg y]

include hy

theorem bound_base : |base a b y| ≤ 1/y^2 := by
  have hp := den_pos a b hy
  rw [base, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← sq]
  exact pow_le_pow_left₀ (sq_nonneg _) (vertical_le a b y) _

theorem bound_side : |side a b y| ≤ 4/y^3 := by
  have hp := den_pos a b hy
  rw [side, abs_div, abs_of_pos (pow_pos hp _), abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<4), abs_of_pos (pow_pos hy _),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 4 * ((y^2)^2 * (y*|a|)) := by ring
    _ ≤ 4 * (den a b y ^ 2 * den a b y) := by
      have := vertical_le a b y
      have := cross_le a b y
      gcongr
    _ = _ := by ring

theorem bound_side2 : |side2 a b y| ≤ 28/y^4 := by
  have hp := den_pos a b hy
  have ha := horizontal_le a b y
  have hv := vertical_le a b y
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (pow_pos hp _), abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (pow_pos hy _), abs_of_nonneg (show 0 ≤ 24*y^2*a^2 / den a b y^4 by positivity)]
  calc
    _ ≤ 4/y^4 + 24/y^4 := by
      apply add_le_add
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ = 4 * (y^2)^3 := by ring
          _ ≤ _ := by gcongr
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ = 24 * ((y^2)^3 * a^2) := by ring
          _ ≤ 24 * (den a b y ^ 3 * den a b y) := by gcongr
          _ = _ := by ring
    _ = _ := by ring

theorem bound_height : |height a b y| ≤ 6/y^3 := by
  have hp := den_pos a b hy
  have hv := vertical_le a b y
  apply (abs_sub _ _).trans
  rw [abs_of_pos (show 0 < 2*y / den a b y ^ 2 by positivity),
    abs_of_pos (show 0 < 4*y^3 / den a b y ^ 3 by positivity)]
  calc
    _ ≤ 2/y^3 + 4/y^3 := by
      apply add_le_add
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ = 2 * (y^2)^2 := by ring
          _ ≤ _ := by gcongr
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ = 4 * (y^2)^3 := by ring
          _ ≤ _ := by gcongr
    _ = _ := by ring

theorem bound_height2 : |height2 a b y| ≤ 46/y^4 := by
  have hp := den_pos a b hy
  have hv := vertical_le a b y
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_of_pos (show 0 < 2 / den a b y ^ 2 by positivity),
    abs_of_pos (show 0 < 20*y^2 / den a b y ^ 3 by positivity),
    abs_of_pos (show 0 < 24*y^4 / den a b y ^ 4 by positivity)]
  calc
    _ ≤ 2/y^4 + 20/y^4 + 24/y^4 := by
      apply add_le_add
      · apply add_le_add
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            _ = 2 * (y^2)^2 := by ring
            _ ≤ _ := by gcongr
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            _ = 20 * (y^2)^3 := by ring
            _ ≤ _ := by gcongr
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ = 24 * (y^2)^4 := by ring
          _ ≤ _ := by gcongr
    _ = _ := by ring

end
end Theory.Droplet
