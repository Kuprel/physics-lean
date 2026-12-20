import math.BMNBESTelescope
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The logarithmic derivative of the normalized gamma kernel is strictly decreasing
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def responseSum (b : ℝ) := (∑' m, sample b m)/b
def normalized (b : ℝ) := kernel b / b

variable {b : ℝ}

theorem response_deriv (hb : 0 < b) :
    HasDerivAt responseSum (((∑' m, sampleRate b m) - ∑' m, sample b m)/b^2) b := by
  have h : b ∈ Ioo 0 (b+1) := ⟨hb,lt_add_one _⟩
  have d := hasDerivAt_tsum_of_isPreconnected
    (g := fun m y => sample y m/y)
    (g' := fun m y => (sampleRate y m-sample y m)/y^2)
    ((weights (by decide : 1 < 3)).mul_left (3*(b+1))) isOpen_Ioo isPreconnected_Ioo
    (fun m y hy => sample_deriv hy.1 m) (by
      intro m y hy
      have h := hy.1
      rw [norm_div,Real.norm_eq_abs (y^2),abs_of_pos (by positivity : 0 < y^2)]
      calc
        _ ≤ (2*y^3*weight 3 m + y^3*weight 3 m)/y^2 := div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (rate_bound h.le m) (sample_bound h.le m)))
          (sq_nonneg _)
        _ = 3*y*weight 3 m := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hy.2]) (weight_pos _ _).le)
    h ((sample_sum hb.le).div_const _) h
  simp only [tsum_div_const,(rate_sum hb.le).tsum_sub (sample_sum hb.le)] at d
  exact d

theorem response_increasing : StrictMonoOn responseSum (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · intro b hb
    exact (response_deriv hb).continuousAt.continuousWithinAt
  intro b hb
  have t : 0 < b := interior_subset hb
  rw [(response_deriv t).deriv]
  exact div_pos (sub_pos.mpr (rate_strict t)) (by positivity)

theorem normalized_deriv (hb : 0 < b) :
    HasDerivAt normalized (-2*responseSum b/b) b := by
  have h : b ∈ Ioo 0 (b+1) := ⟨hb,lt_add_one _⟩
  have d := hasDerivAt_tsum_of_isPreconnected
    (g := fun m y => piece y m/y) (g' := fun m y => -sample y m/y^2)
    ((weights (by decide : 1 < 3)).mul_left (b+1)) isOpen_Ioo isPreconnected_Ioo
    (fun m y hy => piece_deriv hy.1 m) (by
      intro m y hy
      have h := hy.1
      rw [norm_div,norm_neg,Real.norm_eq_abs (y^2),abs_of_pos (by positivity : 0 < y^2)]
      calc
        _ ≤ y^3*weight 3 m/y^2 := div_le_div_of_nonneg_right (sample_bound h.le m)
          (sq_nonneg _)
        _ = y*weight 3 m := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hy.2.le (weight_pos _ _).le)
    h ((pieces b).div_const _) h
  simp only [tsum_div_const,tsum_neg] at d
  unfold normalized kernel
  simp only [mul_div_assoc]
  convert! d.const_mul 2 using 1
  rw [responseSum]
  ring

end
end Theory.PlaneWave.BES
