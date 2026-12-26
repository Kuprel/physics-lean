import Mathlib
import math.Irreducible

/-!
# Integration by nonnegative slices

The nonnegative integral of a slice gives the required majorant.
The hypothesis includes integrability on almost every slice.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

theorem swap {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (m : Measurable f) (v : ∀ z, 0 ≤ f z) (i : Integrable g μ)
    (h : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν ∧ (∫ y, f (x,y) ∂ν) = g x) :
    Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
      (∫ y, ∫ x, f (x,y) ∂μ ∂ν) = ∫ x, g x ∂μ := by
  have a : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨h.mono fun _ e => e.1,i.congr ?_⟩
    filter_upwards [h] with x e
    simp only [Real.norm_of_nonneg (v _),e.2]
  refine ⟨a.integral_prod_right,?_⟩
  rw [← integral_prod_symm f a,integral_prod f a]
  exact integral_congr_ae (h.mono fun _ e => e.2)

end
end Theory.RadialTrace
