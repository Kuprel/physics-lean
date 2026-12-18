import math.ChiralArrays
import physics.FrameDetector
import physics.TorusReadings

namespace Theory.ChiralArrays
noncomputable section
open Filter Charges ChiralMeasure AnomalyTraces PolarizationRates

variable {l : List Kind} {u : ℝ}

open Topology Axioms PolarizationReadings TorusReadings

section Detectors
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : ModelOperations.Operations W}
  (D : TransitionMeter.Meter O)

theorem detector_sources {A B : ArrayProbe} (test : TorusReadings.Paired A B l)
    (closed : ∀ k ∈ l, ∃ m, rotation k.Y (2 * Real.pi * area m) = 1) :
    FrameDetector.probe D l 0 ∧ FrameDetector.probe D l 1 := by
  obtain ⟨left,right⟩ := flux_of_periods test closed
  exact ⟨(FrameDetector.gauss D l 0).mpr left,(FrameDetector.gauss D l 1).mpr right⟩

theorem detector_obstruction :
    TorusReadings.Paired rest rest irrationalList ∧
    ¬ FrameDetector.probe D irrationalList 0 ∧ ¬ FrameDetector.probe D irrationalList 1 := by
  obtain ⟨lab,_,left,right⟩ := irrational_test
  exact ⟨lab,fun h => left ((FrameDetector.gauss D _ _).mp h),
    fun h => right ((FrameDetector.gauss D _ _).mp h)⟩
end Detectors
end
end Theory.ChiralArrays
