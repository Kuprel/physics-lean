import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ContDiff.Comp
import math.CompactSmoothing

/-!
# Fourier decay from derivatives in one direction

We impose no regularity transverse to the chosen direction. In particular
one may cut the test by the indicator of a measurable union of whole
parallel lines. The bound is uniform over unitary characters.
-/
namespace Theory.DirectionalDecay
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The function and its first n line derivatives are integrable. -/
def Regular (μ : Measure E) (v : E) : ℕ → (E → ℂ) → Prop
  | 0, f => Integrable f μ
  | n+1, f => Integrable f μ ∧ ∃ g : E → ℂ,
      (∀ x, HasLineDerivAt ℝ f (g x) x v) ∧ Regular μ v n g

variable {μ : Measure E} {v : E} {f g : E → ℂ} {n : ℕ}

theorem Regular.integrable (h : Regular μ v n f) : Integrable f μ := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Regular.conjugate (h : Regular μ v n f) :
    Regular μ v n (fun x => conj (f x)) := by
  induction n generalizing f with
  | zero => exact Complex.conjCLE.toContinuousLinearMap.integrable_comp h.integrable
  | succ n ih =>
    obtain ⟨hf, g, d, a⟩ := h
    refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf, fun x => conj (g x),
      fun x => ?_, ih a⟩
    exact (show HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0 from d x).star

theorem Regular.indicator (h : Regular μ v n f) {S : Set E} (meas : MeasurableSet S)
    (stable : ∀ x (s : ℝ), x + s • v ∈ S ↔ x ∈ S) :
    Regular μ v n (S.indicator f) := by
  induction n generalizing f with
  | zero => exact h.integrable.indicator meas
  | succ n ih =>
    obtain ⟨hf, g, d, a⟩ := h
    refine ⟨hf.indicator meas, S.indicator g, fun x => ?_, ih a⟩
    change HasDerivAt (fun t : ℝ => S.indicator f (x + t • v)) (S.indicator g x) 0
    by_cases hx : x ∈ S
    · simpa only [Set.indicator_of_mem hx, Set.indicator_of_mem ((stable x _).mpr hx)] using
        (show HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0 from d x)
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (stable x _).mp hx)]
      exact hasDerivAt_const _ _

variable [BorelSpace E] [μ.IsAddHaarMeasure]

theorem of_contDiff (v : E) (h : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    Regular μ v n f := by
  induction n generalizing f with
  | zero => exact h.continuous.integrable_of_hasCompactSupport hc
  | succ n ih =>
    rw [Nat.cast_succ] at h
    refine ⟨h.continuous.integrable_of_hasCompactSupport hc, fun x => fderiv ℝ f x v,
      fun x => ?_, ih ((h.fderiv_right le_rfl).clm_apply contDiff_const) (hc.fderiv_apply ℝ v)⟩
    exact ((h.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt v

variable [FiniteDimensional ℝ E]

theorem parts (hf : Integrable f μ) (hg : Integrable g μ)
    (d : ∀ x, HasLineDerivAt ℝ f (g x) x v)
    (χ : E → ℂ) (c : ℂ) (cont : Continuous χ) (unit : ∀ x, ‖χ x‖ = 1)
    (eigen : ∀ x, HasLineDerivAt ℝ χ (c * χ x) x v) :
    c * (∫ x, f x * χ x ∂μ) = -(∫ x, g x * χ x ∂μ) := by
  have i := CompactSmoothing.integrable_mul μ χ cont.aestronglyMeasurable unit hf
  have j := CompactSmoothing.integrable_mul μ χ cont.aestronglyMeasurable unit hg
  have a : Integrable (fun x => f x * (c * χ x)) μ := by
    simp_rw [mul_left_comm (f _) c]
    exact i.const_mul c
  rw [← integral_const_mul]
  simp_rw [mul_left_comm c (f _)]
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := f) (f' := g) (g := χ) (g' := fun x => c * χ x) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℂ) j a i (fun x _ => d x) (fun x _ => eigen x)

/-- Decay is controlled by the frequency seen in direction v alone. -/
theorem Regular.decay (h : Regular μ v n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : E → ℂ) (c : ℂ), Continuous χ → (∀ x, ‖χ x‖ = 1) →
      (∀ x, HasLineDerivAt ℝ χ (c * χ x) x v) →
      (1 + ‖c‖)^n * ‖∫ x, f x * χ x ∂μ‖ ≤ C := by
  have bound (u χ : E → ℂ) (unit : ∀ x, ‖χ x‖ = 1) :
      ‖∫ x, u x * χ x ∂μ‖ ≤ ∫ x, ‖u x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_mul, unit, mul_one]
  induction n generalizing f with
  | zero =>
    refine ⟨∫ x, ‖f x‖ ∂μ, by positivity, fun χ _ _ unit _ => ?_⟩
    simpa using bound f χ unit
  | succ n ih =>
    obtain ⟨hf,g,d,hg⟩ := h
    obtain ⟨C,hC,estimate⟩ := ih hg
    refine ⟨max (2^(n+1) * ∫ x, ‖f x‖ ∂μ) (2*C), by positivity,
      fun χ c cont unit eigen => ?_⟩
    rcases le_total ‖c‖ 1 with lo|hi
    · exact le_max_of_le_left (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖c‖ ≤ 2) _)
        (bound f χ unit) (norm_nonneg _) (by positivity))
    · apply le_max_of_le_right
      have e := congrArg norm (parts hf hg.integrable d χ c cont unit eigen)
      rw [norm_mul, norm_neg] at e
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (estimate χ c cont unit eigen)
        (by norm_num : (0:ℝ) ≤ 2))
      rw [← e, pow_succ]
      have a := mul_le_mul_of_nonneg_left (by linarith : 1 + ‖c‖ ≤ 2 * ‖c‖)
        (show 0 ≤ (1 + ‖c‖)^n by positivity)
      linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (∫ x, f x * χ x ∂μ))]

end
end Theory.DirectionalDecay
