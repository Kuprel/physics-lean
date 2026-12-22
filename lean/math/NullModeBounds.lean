import math.NullSharpSymbol

/-!
# First moments and uniform bounds on a generator

A smooth profile with compact support away from zero has a Schwartz
current in affine distance. Its first absolute moment controls the
derivative of a dilation.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Mode
variable (v w : Mode) (ℏ : ℝ)

theorem uniform :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ u, ‖v.potential ℏ u‖ ≤ L) ∧ (∀ u, ‖v.current ℏ u‖ ≤ L) := by
  let a := ‖I * κ ℏ‖ * ∫ s, ‖v.amplitude s‖
  let b := ‖(κ ℏ:ℂ)/2‖ * ∫ p, ‖v.value p‖
  refine ⟨max 1 (max a b),le_max_left _ _,?_,?_⟩
  · intro u
    apply le_trans _ ((le_max_left a b).trans (le_max_right _ _))
    rw [potential,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,unit_norm,one_mul])
  intro u
  apply le_trans _ ((le_max_right a b).trans (le_max_right _ _))
  rw [current,wave,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,unit_norm,one_mul])

end Mode

end
end Theory.NullStress
