import math.MassAbel

/-!
# Recovering a sharp counting cutoff by positive differences

The forward difference includes an atom exactly at the threshold.
The backward difference excludes it. Both estimates work at finite
scale. No density is assumed.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open Set

def diff (c h u : ℝ) := square (c+2*h) u - 2*square (c+h) u + square c u

variable {h c u : ℝ}

theorem diff_full (p : 0 < h) (a : u ≤ c) : diff c h u = 2*h^2 := by
  unfold diff square
  rw [max_eq_left (by linarith : 0 ≤ c+2*h-u),max_eq_left (by linarith : 0 ≤ c+h-u),
    max_eq_left (by linarith : 0 ≤ c-u)]
  ring

theorem diff_zero (p : 0 < h) (a : c+2*h ≤ u) : diff c h u = 0 := by
  unfold diff square
  rw [max_eq_right (by linarith : c+2*h-u ≤ 0),max_eq_right (by linarith : c+h-u ≤ 0),
    max_eq_right (by linarith : c-u ≤ 0)]
  norm_num

theorem diff_bounds (p : 0 < h) (c u : ℝ) : diff c h u ∈ Icc 0 (2*h^2) := by
  rcases le_or_gt u c with a|a
  · rw [diff_full p a]; exact ⟨by positivity,le_rfl⟩
  rcases le_or_gt (c+2*h) u with b|b
  · rw [diff_zero p b]; exact ⟨le_rfl,by positivity⟩
  unfold diff square
  rw [max_eq_left (by linarith : 0 ≤ c+2*h-u),max_eq_right (by linarith : c-u ≤ 0)]
  rcases le_total (c+h) u with d|d
  · rw [max_eq_right (sub_nonpos.mpr d)]
    have y : (c+2*h-u)^2 ≤ h^2 := (sq_le_sq₀ (by linarith) p.le).mpr (by linarith)
    constructor <;> nlinarith only [y,sq_nonneg (c+2*h-u)]
  rw [max_eq_left (sub_nonneg.mpr d)]
  have y : (c-u)^2 ≤ h^2 := by
    rw [← neg_sq]
    exact (sq_le_sq₀ (by linarith) p.le).mpr (by linarith)
  constructor <;> nlinarith only [y,sq_nonneg (c-u)]

theorem cut_bounds (p : 0 < h) (c u : ℝ) :
    diff (c-2*h) h u ≤ 2*h^2 * (Iic c).indicator (fun _ => (1:ℝ)) u ∧
    2*h^2 * (Iic c).indicator (fun _ => (1:ℝ)) u ≤ diff c h u := by
  by_cases a : u ≤ c
  · rw [indicator_of_mem (show u ∈ Iic c from a),mul_one,diff_full p a]
    exact ⟨(diff_bounds p _ _).2,le_rfl⟩
  rw [indicator_of_notMem (show u ∉ Iic c from a),mul_zero,
    diff_zero p (show c-2*h+2*h ≤ u by linarith)]
  exact ⟨le_rfl,(diff_bounds p _ _).1⟩

theorem slope_bounds (p : 0 < h) {t x : ℝ} (b : 0 < t) (v : 0 ≤ x) :
    diff (1-2*h) h ((t*x)^2) ≤ 2*h^2 * (Iic t⁻¹).indicator (fun _ => (1:ℝ)) x ∧
    2*h^2 * (Iic t⁻¹).indicator (fun _ => (1:ℝ)) x ≤ diff 1 h ((t*x)^2) := by
  have eq : (t*x)^2 ≤ (1:ℝ) ↔ x ≤ t⁻¹ := by
    rw [← one_pow 2 (M := ℝ),sq_le_sq₀ (mul_nonneg b.le v) zero_le_one,
      mul_comm,← le_div_iff₀ b,one_div]
  have e : (Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) ((t*x)^2) =
      (Iic t⁻¹).indicator (fun _ => (1:ℝ)) x := by
    by_cases u : x ≤ t⁻¹
    · rw [indicator_of_mem (show (t*x)^2 ∈ Iic (1:ℝ) from eq.mpr u),
        indicator_of_mem (show x ∈ Iic t⁻¹ from u)]
    rw [indicator_of_notMem (show (t*x)^2 ∉ Iic (1:ℝ) from mt eq.mp u),
      indicator_of_notMem (show x ∉ Iic t⁻¹ from u)]
  rw [← e]
  exact cut_bounds p 1 ((t*x)^2)

end
end Theory.MassUV
