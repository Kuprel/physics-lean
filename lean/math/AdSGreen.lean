import math.AdSNorm

/-!
# Reflecting domains and the AdS energy form

Integration by parts keeps the boundary term visible until the last step.
For either admissible pure falloff the boundary term in the conjugated
variables vanishes, including at the double root for the log-free choice.
-/
namespace Theory.AdSNormal
open Set MeasureTheory
noncomputable section
variable {a b x : ℝ} {u v : ℝ → ℝ}

theorem powers_eq (b a : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    powers b a x = weight b a x * x * (1-x) := by
  unfold weight powers
  rw [Real.rpow_sub_one hx.1.ne', Real.rpow_sub_one (sub_pos.mpr hx.2).ne']
  have h := hx.1.ne'
  have k := (sub_pos.mpr hx.2).ne'
  field_simp

theorem flux_deriv (b a : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (powers b a) (weight b a x * (b-(a+b)*x)) x := by
  apply (powers_deriv b a hx).congr_deriv
  have h := hx.1.ne'
  have k := (sub_pos.mpr hx.2).ne'
  rw [powers_eq b a hx, slope]
  field_simp
  ring

def form (b a : ℝ) (u v : ℝ → ℝ) (x : ℝ) :=
  4*x*(1-x) * deriv u x * deriv v x + (a+b-1)^2 * (u x * v x)

def flux (b a : ℝ) (u v : ℝ → ℝ) (x : ℝ) :=
  powers b a x * (4 * u x * deriv v x)

theorem green_deriv (b a : ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flux b a u v)
      (weight b a x * form b a u v x - weight b a x * (u x * jacobi b a v x)) x := by
  have h₁ := (hu.differentiable (by norm_num) x).hasDerivAt
  have h₂ := ((hv.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
  apply ((flux_deriv b a hx).fun_mul ((h₁.const_mul 4).fun_mul h₂)).congr_deriv
  rw [powers_eq b a hx]
  unfold form jacobi
  ring

theorem form_cont (b a : ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    Continuous (form b a u v) := by
  have cu := hu.continuous
  have cv := hv.continuous
  have du := hu.continuous_deriv (by norm_num)
  have dv := hv.continuous_deriv (by norm_num)
  unfold form
  fun_prop

theorem jacobi_cont (b a : ℝ) (hv : ContDiff ℝ 2 v) :
    Continuous (jacobi b a v) := by
  have cv := hv.continuous
  have dv := hv.continuous_deriv (by norm_num)
  have d₂ := (hv.deriv' (n := 1)).continuous_deriv le_rfl
  unfold jacobi
  fun_prop

theorem pure_reflecting (hb : 0 < b) (ha : 0 < a) (u v : ℝ → ℝ) :
    flux b a u v 0 = 0 ∧ flux b a u v 1 = 0 := by
  simp [flux, powers, Real.zero_rpow hb.ne', Real.zero_rpow ha.ne']

theorem green (hb : 0 < b) (ha : 0 < a) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    (∫ x in Ioo (0:ℝ) 1, weight b a x * (u x * jacobi b a v x)) =
      ∫ x in Ioo (0:ℝ) 1, weight b a x * form b a u v x := by
  have hi := weighted_int hb ha (form_cont b a hu hv)
  have hj := weighted_int hb ha (hu.continuous.mul (jacobi_cont b a hv))
  simp only [Pi.mul_apply] at hj
  have hp : Continuous (powers b a) :=
    (Real.continuous_rpow_const hb.le).mul
      ((continuous_const.sub continuous_id').rpow_const fun _ => .inr ha.le)
  have hc : Continuous (flux b a u v) :=
    hp.mul ((continuous_const.mul hu.continuous).mul (hv.continuous_deriv (by norm_num)))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hc.continuousOn (fun _ hx => green_deriv b a hu hv hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hi.sub hj))
  obtain ⟨h₀,h₁⟩ := pure_reflecting hb ha u v
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub hi hj, h₁,h₀,sub_zero] at ht
  exact (sub_eq_zero.mp ht).symm

theorem energy_bound (hb : 0 < b) (ha : 0 < a) (hu : ContDiff ℝ 2 u) :
    (a+b-1)^2 * (∫ x in Ioo (0:ℝ) 1, weight b a x * (u x)^2) ≤
      ∫ x in Ioo (0:ℝ) 1, weight b a x * (u x * jacobi b a u x) := by
  rw [green hb ha hu hu, ← integral_const_mul]
  refine integral_mono_ae ((weighted_int hb ha (hu.continuous.pow 2)).const_mul _)
    (weighted_int hb ha (form_cont _ _ hu hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr hx.2
  have hp := weight_pos b a hx
  simp only [form]
  nlinarith [show 0 ≤ weight b a x * (4*x*(1-x)) * (deriv u x)^2 by positivity]

theorem eigen_distinct (hb : 0 < b) (ha : 0 < a) {n m : ℕ} (hn : n ≠ m) :
    (freq b a n)^2 ≠ (freq b a m)^2 := by
  have hs : (1:ℝ) ≤ (n:ℝ) + m := by exact_mod_cast (show 1 ≤ n+m by omega)
  have hne : (n:ℝ) ≠ m := by exact_mod_cast hn
  intro he
  unfold freq at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · apply hne
    linarith
  · linarith

theorem orthogonal (hb : 0 < b) (ha : 0 < a) {n m : ℕ} (hne : n ≠ m) :
    (∫ x in Ioo (0:ℝ) 1, weight b a x * (poly b a n x * poly b a m x)) = 0 := by
  have h (i j : ℕ) :
      (freq b a j)^2 * (∫ x in Ioo (0:ℝ) 1, weight b a x * (poly b a i x * poly b a j x)) =
        ∫ x in Ioo (0:ℝ) 1, weight b a x * form b a (poly b a i) (poly b a j) x := by
    rw [← green hb ha (poly_smooth _ _ _) (poly_smooth _ _ _), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [poly_eigen hb]
    ring
  have e := h m n
  have hform : form b a (poly b a m) (poly b a n) = form b a (poly b a n) (poly b a m) := by
    ext x
    unfold form
    ring
  simp_rw [hform, mul_comm (poly b a m _)] at e
  exact (mul_eq_mul_right_iff.mp (e.trans (h n m).symm)).resolve_left (eigen_distinct hb ha hne)

end
end Theory.AdSNormal
