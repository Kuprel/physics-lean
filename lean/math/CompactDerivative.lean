import Mathlib
import math.Irreducible

/-!
# Compact boundary terms in finite dimensions

An integrated directional derivative vanishes for every translation
invariant Haar measure. Only one continuous derivative is needed.
-/

namespace Theory
open MeasureTheory Measure Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [IsAddHaarMeasure μ] {f : E → ℝ}

theorem compact_boundary (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (u : E) :
    Integrable (fun x => fderiv ℝ f x u) μ ∧ (∫ x, fderiv ℝ f x u ∂μ) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x u) μ := by
    apply ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hc fun x hx => by rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
  refine ⟨hi,?_⟩
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ => (1:ℝ)) (g := f) (v := u) (by simp)
    (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using ht

theorem compact_boundary_on (hf : ContDiff ℝ 1 f) {K : Set E} (hk : IsCompact K)
    (hz : ∀ x ∉ K, f x = 0) (u : E) : (∫ x in K, fderiv ℝ f x u ∂μ) = 0 := by
  have hs : tsupport f ⊆ K :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hz x h)) hk.isClosed
  have ho : ∀ x ∉ K, fderiv ℝ f x u = 0 :=
    fun x hx => by rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  exact (compact_boundary μ hf (HasCompactSupport.intro hk hz) u).2

end Theory
