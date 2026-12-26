import Mathlib
import math.Irreducible

/-!
# A second moment detects variation across a full-support mixture

For a continuous complex reading on a compact space, factorization
of just its conjugate pair forces constancy, including on null sets.
-/
namespace Theory.PhaseVariance
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ}

theorem identity (μ : Measure X) [IsProbabilityMeasure μ] (c : Continuous f) :
    (∫ x, conj (f x) * f x ∂μ) - conj (∫ x, f x ∂μ) * (∫ x, f x ∂μ) =
      ((∫ x, ‖f x - ∫ y, f y ∂μ‖^2 ∂μ : ℝ) : ℂ) := by
  let z := ∫ y, f y ∂μ
  have i := c.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have j : Integrable (fun x => conj (f x)) μ :=
    c.star.integrable_of_hasCompactSupport (.of_compactSpace _)
  have a : Integrable (fun x => conj (f x) * f x) μ :=
    (c.star.mul c).integrable_of_hasCompactSupport (.of_compactSpace _)
  have u (y : ℂ) : ((‖y-z‖^2 : ℝ) : ℂ) =
      (conj y*y - conj y*z) - conj z*(y-z) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,map_sub]
    ring
  rw [← integral_complex_ofReal]
  change _ = ∫ x, ((‖f x-z‖^2 : ℝ) : ℂ) ∂μ
  simp_rw [u]
  have k : (∫ x, f x - z ∂μ) = 0 := by
    rw [integral_sub i (integrable_const z)]
    simp [z]
  have k₁ : Integrable (fun x => conj (f x) * f x - conj (f x) * z) μ :=
    a.sub (j.mul_const z)
  have k₂ : Integrable (fun x => conj z * (f x - z)) μ :=
    (i.sub (integrable_const z)).const_mul _
  rw [integral_sub k₁ k₂,
    integral_sub a (j.mul_const z),integral_mul_const,integral_conj,integral_const_mul,k,
    mul_zero,sub_zero]

theorem constant [μ.IsOpenPosMeasure] (c : Continuous f)
    (h : (∫ x, conj (f x) * f x ∂μ) = conj (∫ x, f x ∂μ) * (∫ x, f x ∂μ)) (x : X) :
    f x = ∫ y, f y ∂μ := by
  have r := identity μ c
  rw [h,sub_self,eq_comm,Complex.ofReal_eq_zero] at r
  by_contra e
  have z := ((c.sub (continuous_const (y := ∫ y, f y ∂μ))).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) (.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := x) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)))
  exact z.ne' r

end
end Theory.PhaseVariance
