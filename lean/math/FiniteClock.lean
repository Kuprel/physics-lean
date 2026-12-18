import math.MeasurableClock
import math.FiniteLaboratories

/-!
# The stationary time law for an isolated finite laboratory

A clock specifies the reversible state of evolution D t relative to a
common reference. No regularity of D or choice of D 0 is built into
the data. Intervals compare the same history at two clock readings.
-/
namespace Theory
noncomputable section
open Set StateCount ModelOperations QuantumTheory PartOnePremises

namespace Clock
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  (D : ℝ → O.changesˣ)

/-- The unique reversible change carrying D a to D b. -/
def interval (a b : ℝ) : O.changesˣ := D b * (D a)⁻¹

theorem carries (a b : ℝ) : interval D a b * D a = D b := by
  simp [interval]

theorem unique (a b : ℝ) (g : O.changesˣ) : g * D a = D b ↔ g = interval D a b :=
  ⟨fun h => mul_right_cancel (h.trans (carries D a b).symm),
    fun h => h.symm ▸ carries D a b⟩

theorem compose (a b c : ℝ) : interval D b c * interval D a b = interval D a c := by
  apply (unique D a c _).mp
  rw [mul_assoc, carries, carries]

/-- Compare a fixed preparation and test after shifting both endpoints. -/
def readings (offset : ℝ) (times : ℝ × ℝ) (outcome : O.states × O.effects) : ℝ :=
  outcome.2.val (operator O (interval D (times.1 + offset) (times.2 + offset)) outcome.1.val)
end Clock
end
end Theory
