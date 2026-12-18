import math.LogarithmicPole

/-!
# Fourier transform away from the contact term

All Fourier identities are paired with Schwartz test functions. The
inverse-cube expression is used only away from the origin.
-/
namespace Theory.LogarithmicPole
noncomputable section
open Real Set MeasureTheory FourierTransform QEDCoulomb
open scoped SchwartzMap

def cube (x : Space) := 1/(2*π*‖x‖^3)

theorem evaluate {x : Space} (hx : x ≠ 0) :
    (∫ s in Ioi (0:ℝ), screened s x) = cube x := by
  have hr := norm_pos_iff.mpr hx
  have a := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<2 by norm_num)
    (show 0 < 2*π*‖x‖ by positivity)
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_two,
    show (2:ℝ) = 1+1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one] at a
  simp only [rpow_one,mul_one,one_add_one_eq_two] at a
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun s => screened s x) (show (0:ℝ)<2 by norm_num)]
  calc
    _ = 2*π/‖x‖ * ∫ t in Ioi (0:ℝ), t * exp (-(2*π*‖x‖*t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [smul_eq_mul,show (2:ℝ)-1 = 1 by norm_num,rpow_one,rpow_two,screened,
        YukawaLayers.tail,sqrt_sq (le_of_lt ht),show 2*π*t*‖x‖ = 2*π*‖x‖*t by ring]
      ring
    _ = _ := by rw [a,cube]; field_simp

variable {φ : 𝓢(Space, ℂ)} {r : ℝ}

theorem away (hr : 0 < r) (h : ∀ x, ‖x‖ < r → φ x = 0) :
    Integrable (fun x => cube x * ‖φ x‖) := by
  refine (φ.integrable.norm.const_mul (1/(2*π*r^3))).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold cube
    fun_prop) ?_
  filter_upwards with x
  rcases lt_or_ge ‖x‖ r with hx|hx
  · simp [h x hx]
  rw [Real.norm_of_nonneg (by unfold cube; positivity)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx _) (by positivity))) (norm_nonneg _)

theorem transform (hr : 0 < r) (h : ∀ x, ‖x‖ < r → φ x = 0) :
    (∫ k, log (‖k‖^2) • (𝓕 φ) k) = ∫ x, -cube x • φ x := by
  have e : φ 0 = 0 := h _ (by simpa using hr)
  simp only [neg_smul,integral_neg]
  rw [spectral,pair_layers φ cube screened (by
    unfold Function.uncurry screened YukawaLayers.tail; fun_prop)
    (by intro t ht x; unfold screened YukawaLayers.tail; positivity)
    (fun _ hx => evaluate hx) (by intro x hx; unfold cube; positivity) (away hr h),
    ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => one_layer φ e hs

/-- The arbitrary subtraction scale changes only the value at contact. -/
theorem rescale {μ : ℝ} (hμ : 0 < μ) (hr : 0 < r) (h : ∀ x, ‖x‖ < r → φ x = 0) :
    (∫ k, log ((2*π*‖k‖)^2/μ^2) • (𝓕 φ) k) = ∫ x, -cube x • φ x := by
  have e : φ 0 = 0 := h _ (by simpa using hr)
  have hi : Integrable (fun k => log (‖k‖^2) • (𝓕 φ) k) := by
    refine (test_integrable (𝓕 φ)).mono' ?_ (.of_forall fun _ => le_of_eq (norm_smul _ _))
    apply Measurable.aestronglyMeasurable
    fun_prop
  have a : ∀ᵐ k : Space, k ≠ 0 := by simp [ae_iff]
  calc
    _ = ∫ k, log (‖k‖^2) • (𝓕 φ) k + log ((2*π)^2/μ^2) • (𝓕 φ) k := by
      apply integral_congr_ae
      filter_upwards [a] with k hk
      rw [← add_smul,← Real.log_mul (by positivity) (by positivity)]
      congr 2
      ring
    _ = _ := by
      have ia : Integrable (fun k : Space => log ((2*π)^2/μ^2) • (𝓕 φ) k) :=
        (𝓕 φ).integrable.smul (log ((2*π)^2/μ^2))
      rw [integral_add hi ia,integral_smul,at_origin,e,
        smul_zero,add_zero,transform hr h]

end
end Theory.LogarithmicPole
