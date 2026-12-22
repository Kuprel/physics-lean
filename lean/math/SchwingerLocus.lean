import math.SchwingerWindows
import math.SchwingerRefine

/-!
# A fixed configuration of distinct times in the support of the deficit

The localized products with uniform excess have centers converging to
one configuration. Any nonnegative product positive there dominates a
positive multiple of one of these localized products.
-/
namespace Theory.SchwingerLocus
open Filter Topology Finset
open BulkDistribution (Plane Test)

open SchwingerGrowth (Points tensor)
open SchwingerDefect (deficit)
noncomputable section
variable {t : ℝ}

open Metric

theorem majorant (f g : Test) (x : Plane) {r : ℝ} (p : ∀ z, 0 ≤ f z)
    (b : 0 < f x) (u : ∀ z, dist z x < r → f x/2 < f z)
    (h : ∀ z, g z ≠ 0 → dist z x < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, g z ≤ C * f z := by
  have c := HasCompactSupport.intro (isCompact_closedBall x r)
    (show ∀ z ∉ closedBall x r, g z = 0 from fun z q =>
      by_contra fun m => q (mem_closedBall.mpr (h z m).le))
  obtain ⟨B,l⟩ := c.exists_bound_of_continuous g.continuous
  have d : 0 ≤ B/(f x/2) := div_nonneg ((norm_nonneg _).trans (l x)) (half_pos b).le
  refine ⟨_,d,fun z => ?_⟩
  by_cases e : g z = 0
  · rw [e]; exact mul_nonneg d (p z)
  have t := l z
  rw [Real.norm_eq_abs] at t
  refine ((le_abs_self _).trans t).trans ?_
  exact (div_mul_cancel₀ B (half_pos b).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (u z (h z e)).le d)

theorem inside (b : SchwingerWindows.Window) (i : Fin 4) :
    tsupport ⇑(b.f i) ⊆ {z | b.start i ≤ z.1 ∧ z.1 ≤ b.start i + b.width i} := by
  refine closure_minimal (fun z h => b.located i z h) ?_
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)

end
end Theory.SchwingerLocus
