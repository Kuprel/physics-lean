import math.StorageReadings
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Set Real Spacelike MeasureTheory ExperimentalConditions

open StorageReadings

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ} {W : ℕ}

namespace StorageReadings

omit [Fintype X] [MeasurableSingletonClass X] in
theorem _root_.Theory.ExperimentalConditions.StorageExperiment.messages (lab : StorageExperiment D r W) : 0 < W := by
  obtain ⟨R,_⟩ := lab.read
  exact R.messages

omit [Fintype X] [MeasurableSingletonClass X] in
theorem cover (C : Cones X) (lab : StorageExperiment D r W) :
    C.Covers D.L r ∧ ∀ y, MeasurableSet (r y) :=
  ⟨fun y _ hx => (C.past_iff D.length).mpr (lab.bounded y hx),lab.measurable⟩

theorem localized_record (C : Cones X) (lab : StorageExperiment D r W) :
    C.Covers D.L r ∧ 0 < D.regionEntropy r ∧ log W ≤ D.regionEntropy r ∧
    (∀ y, MeasurableSet (r y)) ∧
    (∀ y x, x ∈ r y → 0 ≤ (D.j y).u (0,x)) ∧
    (∀ y, IntegrableOn (fun x => (D.j y).u (0,x)) (r y)) ∧
    Integrable (fun y => (D.j y).onSlice (r y)) Measure.count ∧
    Nonempty (D.Record r W) := by
  obtain ⟨R,read⟩ := lab.read
  exact localized_of_register C R lab.bounded lab.measurable read

theorem crosses (C : Cones X) (lab : StorageExperiment D r W) (closed : D.NoLeakage) :
    log W ≤ D.sheetEntropy := by
  obtain ⟨past,_,_,_,_,_,_,⟨record⟩⟩ := localized_record C lab
  rw [← AreaCapacity.record_entropy lab.messages]
  exact record.crosses past closed
end StorageReadings
end
end Theory
