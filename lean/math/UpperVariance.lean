import math.UpperExtension

/-!
# Vector concentration from a planar L¹ error

Square the norm after averaging in the Hilbert space. This avoids
replacing a product of measurements by a product of expectations.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {y : ℝ}

theorem extend_sq {f : ℂ → H} {g : ℂ → ℝ} (hg : Integrable g)
    (h : ∀ z, ‖f z‖^2 ≤ g z) (x : ℂ) (hy : 0 < y) :
    ‖extend f x y‖^2 ≤ 1 / (π*y^2) * ∫ z, g z := by
  let a := ‖extend f x y‖
  have ha : 0 ≤ a := norm_nonneg _
  have m := kernel_integrable x hy
  have b : ‖∫ z, (2*a) • (kernel x y z • f z)‖ ≤
      ∫ z, kernel x y z * a^2 + 1/y^2 * g z := by
    refine norm_integral_le_of_norm_le ((m.mul_const _).add (hg.const_mul _)) (ae_of_all _ fun z => ?_)
    have hk := kernel_nonneg x y z
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg hk]
    have hg0 := (sq_nonneg _).trans (h z)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (kernel_bound x hy z) hg0))
    nlinarith [mul_nonneg hk (sq_nonneg (a - ‖f z‖)), mul_le_mul_of_nonneg_left (h z) hk]
  have e : (∫ z, kernel x y z • f z) = π • extend f x y := by
    rw [extend, smul_inv_smul₀ pi_ne_zero]
  rw [integral_smul, e, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_pos pi_pos, integral_add (m.mul_const _) (hg.const_mul _),
    integral_mul_const, integral_const_mul, kernel_mass x hy] at b
  change 2*a * (π*a) ≤ π*a^2 + 1/y^2 * (∫ z, g z) at b
  change a^2 ≤ _
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  rw [one_div, ← div_eq_inv_mul, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at b
  linarith


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : ℂ → E →L[ℂ] E} {d : ℂ → ℝ}

theorem extend_centered (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1) (hd : Integrable d)
    (x : ℂ) (hy : 0 < y) (v : E) :
    extend A x y v - (Complex.ofReal (extend d x y)) • v =
      extend (fun z => A z v - (d z : ℂ) • v) x y := by
  have hi := (ContinuousLinearMap.apply ℂ E v).integrable_comp (bounded_integrable hc hb x hy)
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at hi
  have hj : Integrable (fun z => kernel x y z • d z) := by
    refine (hd.norm.const_mul (1/y^2)).mono'
      ((kernel_cont x hy).aestronglyMeasurable.smul hd.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (kernel_bound x hy z) (norm_nonneg _)
  rw [extend_apply hc hb x hy, extend, extend, extend, Complex.coe_smul, smul_assoc,
    ← smul_sub, ← integral_smul_const, ← integral_sub hi (hj.smul_const v)]
  simp only [smul_sub, Complex.coe_smul, smul_assoc]

theorem extend_error (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1)
    (hd : Integrable d) {g : ℂ → ℝ} (hg : Integrable g)
    {v : E} (h : ∀ z, ‖A z v - (d z : ℂ) • v‖^2 ≤ g z) (x : ℂ) (hy : 0 < y) :
    ‖extend A x y v - (Complex.ofReal (extend d x y)) • v‖^2 ≤ 1/(π*y^2) * ∫ z, g z := by
  rw [extend_centered hc hb hd x hy]
  exact extend_sq hg h x hy

end
end Theory.Droplet
