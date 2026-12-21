import math.MassEndpoint

/-!
# Comparing the scalar profile to the exponential reading

The region close to the first mass carries a nearly constant
coefficient. The remaining contribution is controlled by a single
finite scalar reading at time one.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassProfile

variable {F L : ℝ → ℝ} {μ : Measure ℝ} {m x t s a b : ℝ}

theorem scaled_zero (u : 0 ≤ x) (p : 0 < t) :
    t*√t*kernel t x = exp (-t*x)*profile x t⁻¹ := by
  rw [kernel_eq u p]
  field_simp

theorem near_lower (u : 0 ≤ m) (v : m ≤ x) (p : 1 ≤ t) :
    exp (-t*x)*profile m 0 ≤ t*√t*kernel t x := by
  have h := zero_lt_one.trans_le p
  rw [scaled_zero (u.trans v) h]
  exact mul_le_mul_of_nonneg_left
    (compare_profile u v (by positivity) (inv_le_one_of_one_le₀ p)) (exp_pos _).le

theorem threshold_upper (u : 0 ≤ x) (v : t⁻¹ ≤ s) (w : s ≤ 1) (p : 1 ≤ t) :
    t*√t*kernel t x ≤ exp (-t*x)*profile a s + exp (a*(1-t))*kernel 1 x := by
  have h := zero_lt_one.trans_le p
  rcases le_total x a with b|b
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le (kernel_pos u le_rfl).le)
    rw [scaled_zero u h]
    exact mul_le_mul_of_nonneg_left (compare_profile u b v w) (exp_pos _).le
  apply le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (MassProfile.nonneg _ _))
  have y := scaled_kernel_anti u b (s:=1) le_rfl p
  rw [mul_assoc (exp (a*t)),sqrt_one,one_mul,mul_one,← le_div_iff₀' (exp_pos _)] at y
  rw [mul_sub,exp_sub,div_mul_eq_mul_div]
  exact y

theorem Law.ratio_lower (d : Law F μ) (r : LaplaceTests.Represents L μ)
    (u : 0 ≤ m) (v : μ (Iio m) = 0) (p : 1 ≤ t) :
    L t*profile m 0 ≤ t*√t*F t := by
  have h := zero_lt_one.trans_le p
  rw [r.value _ h,d.value _ h,← integral_mul_const,← integral_const_mul]
  refine integral_mono_ae ((r.finite _ h).mul_const _) ((d.integrable _ h).const_mul _) ?_
  exact (MassLaplace.supported.mp v).mono fun _ b => near_lower u b p

theorem Law.ratio_upper (d : Law F μ) (r : LaplaceTests.Represents L μ)
    (a : ℝ) (v : t⁻¹ ≤ s) (w : s ≤ 1) (p : 1 ≤ t) :
    t*√t*F t ≤ L t*profile a s + exp (a*(1-t))*F 1 := by
  have h := zero_lt_one.trans_le p
  rw [r.value _ h,d.value _ h,d.value 1 zero_lt_one,← integral_mul_const,
    ← integral_const_mul,← integral_const_mul,← integral_add ((r.finite _ h).mul_const _)
      ((d.integrable _ zero_lt_one).const_mul _)]
  refine integral_mono_ae ((d.integrable _ h).const_mul _)
    (((r.finite _ h).mul_const _).add ((d.integrable _ zero_lt_one).const_mul _)) ?_
  exact r.support.mono fun _ b => threshold_upper b v w p

end
end Theory.MassUV
