import math.BMNWrapSplit
import physics.BMNWrapShifted

/-!
# Partial fractions over the real line, including charge one
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter

theorem box_ae (r : ℝ) : ∀ᵐ x, 0 < box r x := by
  have single (c : ℝ) : ∀ᵐ x, x ≠ c := by simp [ae_iff]
  filter_upwards [single center,single (-center)] with x a b
  have s : x+center ≠ 0 := by rwa [ne_eq,← eq_neg_iff_add_eq_zero]
  have t : x+-center ≠ 0 := by rwa [← sub_eq_add_neg,sub_ne_zero]
  rw [box_eq]
  unfold shifted
  positivity

theorem partial_fractions {q : ℝ} (hq : 0 < q) :
    ∀ᵐ x, mirror q x = middle q x + side q x + side (-q) x := by
  filter_upwards [box_ae (q-1),box_ae (q+1)] with x a b
  exact split_identity hq a b

end
end Theory.PlaneWave.Wrapping
