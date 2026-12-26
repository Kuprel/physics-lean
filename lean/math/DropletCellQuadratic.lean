import math.DropletCellModel
import math.DropletAffineModel

/-!
# Consistency with the dipole and quadrupole quantization

The quadratic commutator gives four times the vacuum energy.
Common translation accounts for exactly two units in the squared
norm. This yields the same calibration as the affine brackets.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Finset

variable {N q : ℕ}

theorem second_diagonal (j : ℕ) : diagonal 2 j = 4 * energy j := by
  rw [diagonal_eq,energy]
  cases j with
  | zero => norm_num [Nat.ascFactorial,Nat.descFactorial]
  | succ j =>
    simp [Nat.ascFactorial,Nat.descFactorial]
    ring

theorem second_total (N : ℕ) : total (filled N) 2 = 2 * (N:ℝ)^2 := by
  rw [total,ite_eq_right (by decide),(filling N).moment_eq]
  simp_rw [second_diagonal]
  rw [← mul_sum,energy_total,Affine.disk_value]
  ring

theorem second_centered (h : 0 < N) : centered N 2 = 2 * ((N:ℝ)^2-1) := by
  have d := congrFun (recover.mpr (rfl : centered N =
    shift (-(N:ℝ)⁻¹) (total (filled N)))) 2
  rw [shift_choose,second_total] at d
  norm_num [sum_range_succ,Nat.choose,Nat.factorial,centered_one h,centered_zero] at d
  field_simp at d
  linarith

def standard (N q : ℕ) := Real.sqrt (centered N q / (N:ℝ)^q) / N

theorem standard_sq (h : 2 ≤ N) (q : ℕ) :
    standard N q ^ 2 = centered N q / (N:ℝ)^q / (N:ℝ)^2 := by
  rw [standard,div_pow,Real.sq_sqrt (div_nonneg (nonnegative h q) (by positivity))]

theorem standard_pos (d : 2 ≤ q) (h : q ≤ N) : 0 < standard N q := by
  have : 0 < N := by omega
  have p := positive d h
  unfold standard
  positivity

theorem affine (h : 2 ≤ N) : standard N 2 = Affine.standard N := by
  have n : 0 < N := by omega
  apply (sq_eq_sq₀ (standard_pos le_rfl h).le (Affine.standard_pos h).le).mp
  rw [standard_sq h,second_centered n,Affine.standard_sq n]
  field_simp

end
end Theory.Droplet.Cell
