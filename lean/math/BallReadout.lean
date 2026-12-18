import math.Ball
import math.Qubit

/-! # Distinguishing antipodal states and the qubit trace formula -/
namespace Theory.Connections
open scoped RealInnerProductSpace

/-- Perfectly separating two unknown states of the ball already determines
the odds everywhere. There is no need to assume a unit direction. -/
theorem separating_measurement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n s w : E) (α : ℝ) (hn : ‖n‖ ≤ 1) (hs : ‖s‖ ≤ 1) (range : Ball.IsMeasurement α w)
    (yes : α + ⟪w, n⟫ = 1) (no : α + ⟪w, s⟫ = 0) :
    ∀ r, α + ⟪w, r⟫ = (1 + ⟪n, r⟫) / 2 := by
  obtain ⟨rfl, unit⟩ := (Ball.distinguishable_iff n s hn hs).mp ⟨α, w, range, yes, no⟩
  exact Ball.born_rule_on_the_ball n w α unit range yes no

/-- The measurement just derived agrees with the two by two trace rule. -/
theorem trace_of_separating_measurement (n s w : EuclideanSpace ℝ (Fin 3))
    (α : ℝ) (hn : ‖n‖ ≤ 1) (hs : ‖s‖ ≤ 1) (range : Ball.IsMeasurement α w)
    (yes : α + ⟪w, n⟫ = 1) (no : α + ⟪w, s⟫ = 0) (r : EuclideanSpace ℝ (Fin 3)) :
    (Qubit.ρ (n 0) (n 1) (n 2) * Qubit.ρ (r 0) (r 1) (r 2)).trace =
      ((α + ⟪w, r⟫ : ℝ) : ℂ) := by
  rw [Qubit.born_rule, separating_measurement n s w α hn hs range yes no]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

end Theory.Connections
