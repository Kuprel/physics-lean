import math.PartialReadings
import physics.Axioms

namespace Theory.Axioms

variable {I X : Type*} (valid : I → X → Prop) (value : I → X → ℝ)

/-- The two labels of the same eligible experiment can be compared
on one fixed probability scale. Invalid observations are never used. -/
theorem A22.partial_iff : A22 (PartialReadings.read valid value) ↔
    PartialReadings.Agree valid value := by
  rw [PartialReadings.agree_iff]
  refine ⟨fun h p => h true false p (),fun h i j p _ => ?_⟩
  cases i <;> cases j
  · rfl
  · exact (h p).symm
  · exact h p
  · rfl

/-- Calibrated experimental readings imply the comparison. Neither
the extension to other inputs nor the particular scale is needed. -/
theorem A22.of_calibration {r : I → X → Unit → ℝ} (same : A22 r)
    {meter : ℝ → ℝ} (inj : Function.Injective meter)
    (cal : ∀ i x, valid i x → r i x () = meter (value i x)) :
    A22 (PartialReadings.read valid value) := by
  apply (A22.partial_iff valid value).mpr
  intro i j x hi hj
  exact inj ((cal i x hi).symm.trans ((same i j x ()).trans (cal j x hj)))

end Theory.Axioms
