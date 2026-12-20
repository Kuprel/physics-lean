import math.DropletCellQuadratic

/-!
# The quartic vacuum norm from the occupied levels

The orders two and four give the relative wave units for two
quadratic emissions versus one quartic emission.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Finset

variable {N : ℕ}

theorem first_total (h : 1 ≤ N) : total (filled N) 1 = N := by
  rw [(filling N).occupied_trace one_pos,sum_Ico_eq_sum_range,Nat.sub_sub_self h]
  simp [Nat.ascFactorial]
  exact_mod_cast Nat.sub_add_cancel h

theorem third_total (h : 3 ≤ N) :
    total (filled N) 3 = 3 * (N:ℝ)^3 + 3 * N := by
  rw [(filling N).occupied_trace (by decide : 0 < (3:ℕ)),sum_Ico_eq_sum_range,
    Nat.sub_sub_self h]
  norm_num [sum_range_succ,Nat.ascFactorial,Nat.cast_sub h]
  ring

theorem fourth_total (h : 4 ≤ N) :
    total (filled N) 4 = 4 * (N:ℝ)^4 + 20 * (N:ℝ)^2 := by
  rw [(filling N).occupied_trace (by decide : 0 < (4:ℕ)),sum_Ico_eq_sum_range,
    Nat.sub_sub_self h]
  norm_num [sum_range_succ,Nat.ascFactorial,Nat.cast_sub h]
  ring

theorem fourth_centered (h : 4 ≤ N) :
    centered N 4 = 4 * ((N:ℝ)^2-1) * ((N:ℝ)^4-6*(N:ℝ)^2+18) / (N:ℝ)^2 := by
  have n : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [centered,shift_choose]
  norm_num [sum_range_succ,Nat.choose,Nat.factorial,(filling N).count,
    first_total (by omega : 1 ≤ N),second_total,third_total (by omega : 3 ≤ N),fourth_total h]
  field_simp
  ring

end
end Theory.Droplet.Cell
