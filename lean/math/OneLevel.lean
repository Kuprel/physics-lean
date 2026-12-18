import math.OrderedLaboratories

/-!
# A one-level system beside a bit

A one-level system and a bit together have two levels. Test that same
bit both directly and by reading its bit marginal. Both lists of readings
have the same range by independent preparation. Separating tests make
the first list injective. By convexity of the preparation set the
joint list has a convex range, so finite-dimensional rank makes the other
list injective too. This leaves no freedom in the one-level preparation.

Only these two lists of bit probabilities are used. There is no test
separation hypothesis on the one-level system.
-/
namespace Theory.OneLevel
noncomputable section
open Set StateFromTests WeightedTables ModelOperations

abbrev Readings (n : ℕ) := ℝ × (Fin n → ℝ)

variable {S B T U : Type*} (E : Experiment S B B T U) {n : ℕ} (tests : Fin n → U)

def readings (b : B) : Readings n × Readings n :=
  ((1,coords E tests b),(1,coords E tests (E.right b)))

/-- The projection to the two recorded lists. Convexity concerns just the
state set. Adding the two constant coordinates preserves mixtures. -/
def chart : Operations (Readings n × Readings n) where
  states := range (readings E tests)
  effects := {e | ∀ b, e (readings E tests b) ∈ Icc (0:ℝ) 1}
  changes := ⊥
  onto := by
    intro g hg
    rw [Submonoid.mem_bot] at hg
    subst g
    exact image_id _
  valid := by
    rintro e he _ ⟨b,rfl⟩
    exact he b
end
end Theory.OneLevel
