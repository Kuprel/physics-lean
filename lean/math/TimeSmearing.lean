import Mathlib
import math.Irreducible

/-!
# Time derivatives of Schwartz tests against oscillatory modes

Only the time derivative of the mode is required. In particular a radial
phase can be used even at the spatial origin. Four integrations by parts
will give an integrable majorant for the two null frequencies.
-/

namespace Theory.TimeSmearing
noncomputable section
open MeasureTheory LineDeriv
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def step (u : E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ContinuousLinearMap.id ℂ _ - Complex.I • lineDerivOpCLM ℂ 𝓢(E, ℂ) u

def fourth (u : E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (step u).comp ((step u).comp ((step u).comp (step u)))

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

def coefficient (K : E → ℂ) (f : 𝓢(E, ℂ)) := ∫ x, K x * f x

variable {K : E → ℂ} (hc : Continuous K) (hu : ∀ x, ‖K x‖ = 1)

include hc hu in
theorem integrable (f : 𝓢(E, ℂ)) : Integrable (fun x => K x * f x) := by
  apply (f.integrable.norm).mono (hc.mul f.continuous).aestronglyMeasurable
  filter_upwards with x
  simp [hu]

include hu in
theorem estimate (f : 𝓢(E, ℂ)) : ‖coefficient K f‖ ≤ ‖f.toLp 1 volume‖ := by
  rw [SchwartzMap.norm_toLp_one]
  simpa only [coefficient, norm_mul, hu, one_mul] using
    (norm_integral_le_integral_norm (fun x => K x * f x))

variable {u : E} {ω : ℝ} (hd : ∀ x, HasLineDerivAt ℝ K (-Complex.I * ω * K x) x u)

include hc hu hd in
theorem shift (f : 𝓢(E, ℂ)) :
    coefficient K (step u f) = ((1 + ω : ℝ) : ℂ) * coefficient K f := by
  have ht : Integrable (fun x => -Complex.I * ω * K x * f x) := by
    simp only [mul_assoc]
    exact ((integrable hc hu f).const_mul _).const_mul _
  have h : (∫ x, K x * (∂_{u} f) x) = -∫ x, -Complex.I * ω * K x * f x :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (v := u) (f := K) (g := ⇑f)
      (f' := fun x => -Complex.I * ω * K x) (g' := fun x => (∂_{u} f) x)
      ht (integrable hc hu _) (integrable hc hu f) (fun x _ => hd x)
      (fun x _ => (f.hasFDerivAt x).hasLineDerivAt u)
  simp only [mul_assoc, integral_const_mul] at h
  have he (x : E) : K x * step u f x = K x * f x - Complex.I * (K x * (∂_{u} f) x) := by
    simp [step, mul_sub, mul_left_comm]
  unfold coefficient
  simp_rw [he]
  rw [integral_sub (integrable hc hu _) ((integrable hc hu _).const_mul _),
    integral_const_mul, h]
  push_cast
  linear_combination -(↑ω * ∫ x, K x * f x) * Complex.I_sq

include hc hu hd in
theorem decay (f : 𝓢(E, ℂ)) :
    (1 + ω)^4 * ‖coefficient K f‖ ≤ ‖(fourth u f).toLp 1 volume‖ := by
  have h := estimate hu (fourth u f)
  simp only [fourth, ContinuousLinearMap.comp_apply, shift hc hu hd,
    norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  rw [← abs_of_nonneg (show 0 ≤ (1 + ω)^4 from by positivity), abs_pow]
  convert h using 1 <;> first | rfl | ring

end
end Theory.TimeSmearing
