import math.ChargePeriods
import physics.ExperimentalConditions
import physics.ChiralArrays

namespace Theory
noncomputable section
open Filter Topology ExperimentalConditions Charges AnomalyTraces ChiralMeasure PolarizationRates

open ArrayReadings

namespace ArrayReadings

variable {l : List Kind} {A B : ArrayProbe}

/-- Only the two array contrasts are required in the minimal class.
The input trials have the frame-agreement formulation. -/
theorem charge_list (population : FamilyScan l) (a : TorusReadings.trials A l 0)
    (b : TorusReadings.trials B l 1) :
    l.Perm (family (2/3) (-1)) :=
  ChargePeriods.one_copy (FamilyReadings.fermion_family population)
    (TorusReadings.trials_flat.mp a) (TorusReadings.trials_flat.mp b)

theorem quantized (population : FamilyScan l) (pickup : TorusReadings.Paired A B l) :
    l.Perm (family (2/3) (-1)) :=
  ChargePeriods.one_copy (FamilyReadings.fermion_family population) pickup.first pickup.second

/-- All five multiplets return at area six. -/
theorem phase_return (population : FamilyScan l) (pickup : TorusReadings.Paired A B l) :
    ∀ k ∈ l, ∃ m, dark (rotation k.Y (2 * Real.pi * area m)) = 0 :=
  fun k hk => ⟨5,ChargePeriods.return_at_six (quantized population pickup) k hk⟩

theorem periods (population : FamilyScan l) (pickup : TorusReadings.Paired A B l) :
    ∀ k ∈ l, ∃ m, rotation k.Y (2 * Real.pi * area m) = 1 := by
  intro k hk
  obtain ⟨m,hm⟩ := phase_return population pickup k hk
  exact ⟨m,(ref _).mp hm⟩

theorem chiral_flux_balance (pickup : TorusReadings.Paired A B l) (population : FamilyScan l) :
    FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1 :=
  ChiralArrays.flux_of_periods pickup (periods population pickup)

theorem frame_detector_sources {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} (D : TransitionMeter.Meter O)
    (pickup : TorusReadings.Paired A B l) (population : FamilyScan l) :
    FrameDetector.probe D l 0 ∧ FrameDetector.probe D l 1 :=
  ChiralArrays.detector_sources D pickup (periods population pickup)

theorem cancellation (population : FamilyScan l) (pickup : TorusReadings.Paired A B l) :
    Cancel l := ChargePeriods.cancel (quantized population pickup)

/-- All three tests follow with a common regulator and nonzero index. -/
theorem regulated_response (population : FamilyScan l) (pickup : TorusReadings.Paired A B l) :
    ∃ (R : Regulator) (D : ChiralRegulator.Background), ChiralRegulator.index D ≠ 0 ∧
      scan R MeasureWard.flat l 1 1 0 ∧ scan R MeasureWard.flat l 1 0 1 ∧ scan R D l 0 0 1 := by
  let R : Regulator := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
  let D : ChiralRegulator.Background := ⟨1,0,fun _ => 0,fun _ => Equiv.refl _⟩
  have all := ChargePeriods.all_scans (quantized population pickup) R
  exact ⟨R,D,by norm_num [D,ChiralRegulator.index],all _ _ _ _,all _ _ _ _,all _ _ _ _⟩

theorem chiral_measure_invariance (population : FamilyScan l) (pickup : TorusReadings.Paired A B l)
    (R : Regulator) (U V : ChiralRegulator.Background) : consistent R U V l := by
  have z := cancellation population pickup
  intro a b u t
  exact ⟨(invariant_iff _ _ _ _ _ _ _).mpr (z _ _ _ _ _),
    (invariant_iff _ _ _ _ _ _ _).mpr (z _ _ _ _ _)⟩

theorem sums (population : FamilyScan l) (pickup : TorusReadings.Paired A B l) : Consistent l :=
  (FamilyReadings.traces population).mp (cancellation population pickup)

open ChargeTests

theorem detector_family {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} (D : TransitionMeter.Meter O)
    {m : ℕ} (hm : 0 < m) {q r : ℝ} (pickup : TorusReadings.Paired A B (copies m (family q r))) :
    Consistent (family q r) := by
  obtain ⟨a,b⟩ := ChiralArrays.detector_sources D pickup
    (ChargePeriods.repeated_periods hm pickup.first pickup.second)
  exact FrameDetector.gauge_anomaly_cancellation D hm a b

end ArrayReadings
end
end Theory
