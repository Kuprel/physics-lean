import math.LLMInterior

/-!
# Bounded observables in the upper half-space

The third coordinate in the source chart is log y. This gives the
entire interior with no extra boundary condition on a compact source.
The original coordinates are retained for the differential equation.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory Real

abbrev Place := ℂ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {y : ℝ}

def upper (f : ℂ → E) (p : Place) := extend f p.1 (exp p.2)

theorem bounded_integrable (hc : Continuous f) (hb : ∀ z, ‖f z‖ ≤ 1) (x : ℂ) (hy : 0 < y) :
    Integrable (fun z => kernel x y z • f z) := by
  refine (kernel_integrable x hy).mono' ((kernel_cont x hy).smul hc).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg x y z)]
  exact mul_le_of_le_one_right (kernel_nonneg _ _ _) (hb z)

theorem extend_le (hb : ∀ z, ‖f z‖ ≤ 1) (x : ℂ) (hy : 0 < y) : ‖extend f x y‖ ≤ 1 := by
  rw [extend, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pi_pos),
    ← div_eq_inv_mul, div_le_one pi_pos, ← kernel_mass x hy]
  refine norm_integral_le_of_norm_le (kernel_integrable x hy) (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _)]
  exact mul_le_of_le_one_right (kernel_nonneg _ _ _) (hb z)

theorem upper_le (hb : ∀ z, ‖f z‖ ≤ 1) (p : Place) : ‖upper f p‖ ≤ 1 :=
  extend_le hb _ (exp_pos _)

theorem upper_cont (hc : Continuous f) (hb : ∀ z, ‖f z‖ ≤ 1) : Continuous (upper f) := by
  let F (p : Place) (w : ℂ) := weight w • f (exp p.2 • w + p.1)
  have h (p : Place) : upper f p = π⁻¹ • ∫ w, F p w := rescale f _ (exp_pos _)
  simp_rw [funext h]
  refine continuous_const.smul (continuous_iff_continuousAt.mpr fun p => ?_)
  apply tendsto_integral_filter_of_dominated_convergence weight
  · exact Eventually.of_forall fun u => (show Continuous (F u) by
      unfold F weight; fun_prop (disch := intros; positivity)).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ae_of_all _ fun w => ?_
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _)]
    exact mul_le_of_le_one_right (weight_pos _).le (hb _)
  · exact weight_integrable
  · exact ae_of_all _ fun w => (show Continuous (fun p => F p w) by unfold F; fun_prop).tendsto p

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : ℂ → H →L[ℂ] H} {B : ℂ → K →L[ℂ] K}

omit [CompleteSpace H] in
theorem extend_apply (hc : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1) (x : ℂ) (hy : 0 < y)
    (v : H) : extend A x y v = extend (fun z => A z v) x y := by
  rw [extend, extend, smul_apply, ContinuousLinearMap.integral_apply (bounded_integrable hc hb x hy)]
  simp only [smul_apply]

theorem extend_map (hc : Continuous A) (ha : ∀ z, ‖A z‖ ≤ 1)
    (hd : Continuous B) (hb : ∀ z, ‖B z‖ ≤ 1)
    (U : H ≃ₗᵢ[ℂ] K) (e : ∀ z v, U (A z v) = B z (U v)) (x : ℂ) (hy : 0 < y) (v : H) :
    U (extend A x y v) = extend B x y (U v) := by
  rw [extend_apply hc ha _ hy, extend_apply hd hb _ hy, extend, extend]
  change U.toLinearIsometry _ = _
  rw [← Complex.coe_smul, map_smul, ← LinearIsometry.integral_comp_comm]
  simp only [← Complex.coe_smul, map_smul, LinearIsometryEquiv.coe_toLinearIsometry, e]


open scoped InnerProductSpace

theorem extend_pair (hc : Continuous A) (ha : ∀ z, ‖A z‖ ≤ 1) (x : ℂ) (hy : 0 < y)
    (u v : H) :
    ⟪u,extend A x y v⟫_ℂ = extend (fun z => ⟪u,A z v⟫_ℂ) x y := by
  have hi := (ContinuousLinearMap.apply ℂ H v).integrable_comp (bounded_integrable hc ha x hy)
  simp only [ContinuousLinearMap.apply_apply] at hi
  rw [extend, extend, smul_apply, ContinuousLinearMap.integral_apply (bounded_integrable hc ha x hy),
    ← Complex.coe_smul, inner_smul_right, ← integral_inner hi]
  simp only [smul_apply, ← Complex.coe_smul, inner_smul_right, smul_eq_mul]

theorem extend_real (f : ℂ → ℝ) (x : ℂ) (y : ℝ) :
    extend (fun z => (f z : ℂ)) x y = ↑(extend f x y) := by
  simp only [extend, Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul, integral_complex_ofReal]

theorem extend_positive (hc : Continuous A) (ha : ∀ z, ‖A z‖ ≤ 1)
    (hp : ∀ z, (A z).IsPositive) (x : ℂ) (hy : 0 < y) : (extend A x y).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro v
  let f (z : ℂ) := (⟪A z v,v⟫_ℂ).re
  have h (z : ℂ) : ⟪v,A z v⟫_ℂ = (f z : ℂ) := by
    rw [← (hp z).inner_left_eq_inner_right]
    exact ((ContinuousLinearMap.isPositive_iff_complex _).mp (hp z) v).1.symm
  have a : 0 ≤ extend f x y := by
    rw [extend, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr pi_pos).le (integral_nonneg fun z =>
      mul_nonneg (kernel_nonneg _ _ _) ((hp z).re_inner_nonneg_left v))
  rw [← inner_conj_symm, extend_pair hc ha _ hy]
  simp_rw [h, extend_real, Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨trivial,a⟩

end
end Theory.Droplet
