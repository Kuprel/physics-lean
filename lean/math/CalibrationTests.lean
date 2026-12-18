import math.LaboratoryCalibration
import math.ControlAssumptions
import math.ReversibleModels
import math.ControlSettings
import math.ObservedTests
import math.SourceReconstruction

namespace Theory
noncomputable section
open Set StateCount Laboratory Reconstruction

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Group G] [TopologicalSpace G] {ρ : G →* (V →L[ℝ] V)} {S : Set V}

namespace LaboratoryNames

theorem control_lifting (h : CompactSettings ρ) : LiftPaths ρ := by
  let := h.group
  let := h.compact
  let := h.nearby
  exact ControlAssumptions.lift_of_local_paths ρ h.action

/-- Testing a complementary pair on a spanning set is exactly
normalization of the two total readings. The converse uses the zero test. -/
theorem chart_iff {A : System} (w : Apart.Weight A) (C : WeightedChart A S) :
    (∃ (B : Set A.Space) (p : A.Space → ℝ) (f : Module.Dual ℝ (ℝ × V)),
    B ⊆ Apart.base w ∧ Submodule.span ℝ B = ⊤ ∧
    ∀ x ∈ B, p x ∈ Icc (0:ℝ) 1 ∧ f (C.coords x) = p x ∧
      (C.coords x).1 - f (C.coords x) = 1 - p x) ↔
      (WeightedReachability.weight C).total = w.total := by
  constructor
  · rintro ⟨B,p,f,base,spans,tests⟩
    apply OperationModels.normalized_of_spanning spans
    intro x hx
    obtain ⟨_,yes,no⟩ := tests x hx
    change (C.coords x).1 = w.total x
    rw [(base hx).2]
    linarith
  · intro h
    refine ⟨Apart.base w,fun _ => 0,0,Subset.rfl,WeightedReachability.base_spans w,?_⟩
    intro x hx
    have ht : (C.coords x).1 = 1 := (DFunLike.congr_fun h x).trans hx.2
    simp [ht]

theorem weight_calibration {F : ℕ → System} {T : Laboratory.Tomography F}
    {L : Labs T} {C : WeightedChart (F 2) S}
    (h : (WeightedReachability.weight C).total = (L.tests 2).weight.total) : Calibrated T L C :=
  (LaboratoryCalibration.calibration_iff C _).mpr h
end LaboratoryNames
end
end Theory
