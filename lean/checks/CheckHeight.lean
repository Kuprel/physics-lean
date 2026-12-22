import math.HeightInference

/-! # Signed finite-height tests with one probe or two -/
namespace CheckHeight
noncomputable section
set_option autoImplicit false
open Theory.Giant.Sea.Height Filter Topology

theorem neutral_eight :
    let D := distantPanel (by decide : 6 ≤ 8) le_rfl 2 2
    D.det = 0 ∧ D.read = some 1 := by
  have h := forecast (by decide : 6 ≤ 8) le_rfl (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1,h.2.1⟩

theorem observed :
    ∀ᶠ y in atTop, ∃ s t : ℝ, port (exampleEight y).x (exampleEight y).y = some s ∧
      port (exampleEight y).z (exampleEight y).w = some t ∧
      0 < t ∧ t < s ∧ s < 1 :=
  example_eight.2.mono fun _ h => conditional h

theorem missing (y : ℝ) :
    (experiment (by decide : 5 ≤ 8) le_rfl 2 2 y).read = none :=
  (zero_row _ _ (Or.inl (by decide)) y).2

#print axioms matrix_pair
#print axioms bulk_pair
#print axioms Theory.Giant.Sea.Height.compare
#print axioms single
#print axioms same
#print axioms zero_row
#print axioms Panel.invariant
#print axioms Panel.power_ratio
#print axioms Theory.Giant.Sea.Height.normalize
#print axioms no_trial
#print axioms first
#print axioms projected
#print axioms response
#print axioms residual
#print axioms both
#print axioms separates
#print axioms gap_pos
#print axioms direct
#print axioms indirect
#print axioms far_eq
#print axioms determinant
#print axioms forecast
#print axioms calibrated
#print axioms example_eight
#print axioms physical_eight
#print axioms conditional
#print axioms recover
#print axioms observed
#print axioms missing
#print axioms neutral_eight

end
end CheckHeight
