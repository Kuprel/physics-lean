import math.LaplaceArea

/-!
# Bracketing an interval by continuous tests of the exponential

Cancel the exponential damping where the cutoff is nonzero. The
lower and upper values are ordinary interval indicators.
-/
namespace Theory.LaplaceCount
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassUV

variable {F G : ℝ → ℝ} {μ : Measure ℝ} {a b t x : ℝ}

def ramp (a b z : ℝ) :=
  min 1 (max 0 ((z-exp (-b))/(exp (-a)-exp (-b)))) / max z (exp (-b))

theorem ramp_cont (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun _ => (lt_of_lt_of_le
    (exp_pos _) (le_max_right _ _)).ne')

theorem ramp_low (h : a < b) (q : x ≤ a) :
    exp (-x)*ramp a b (exp (-x)) = 1 := by
  have w := exp_lt_exp.mpr (neg_lt_neg h)
  have v := exp_le_exp.mpr (neg_le_neg q)
  have u := (one_le_div (sub_pos.mpr w)).mpr (sub_le_sub v (le_refl _))
  rw [ramp,min_eq_left (u.trans (le_max_right _ _)),max_eq_left (w.le.trans v),
    mul_div_cancel₀ _ (exp_pos _).ne']

theorem ramp_high (h : a < b) (q : b ≤ x) :
    exp (-x)*ramp a b (exp (-x)) = 0 := by
  have w := exp_lt_exp.mpr (neg_lt_neg h)
  have v := exp_le_exp.mpr (neg_le_neg q)
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v)
    (sub_nonneg.mpr w.le)),min_eq_right zero_le_one,zero_div,mul_zero]

theorem ramp_bounds (h : a < b) (x : ℝ) :
    (Iic a).indicator (fun _ => (1:ℝ)) x ≤ exp (-x)*ramp a b (exp (-x)) ∧
      exp (-x)*ramp a b (exp (-x)) ≤ (Iic b).indicator (fun _ => (1:ℝ)) x := by
  constructor
  · by_cases q : x ≤ a
    · rw [indicator_of_mem (mem_Iic.mpr q),ramp_low h q]
    rw [indicator_of_notMem (show x ∉ Iic a from q),ramp]
    positivity
  by_cases q : x ≤ b
  · have w := exp_le_exp.mpr (neg_le_neg q)
    rw [indicator_of_mem (mem_Iic.mpr q),ramp,max_eq_left w,mul_div_cancel₀ _ (exp_pos _).ne']
    exact min_le_left _ _
  rw [indicator_of_notMem (show x ∉ Iic b from q),ramp_high h (le_of_not_ge q)]

end
end Theory.LaplaceCount
