import FromAxioms.ControlAssumptions
import FromAxioms.LaboratoryCalibration
import FromAxioms.SourceReconstruction

/-!
# Separate names for controls and coordinates for preparations

Multiple device settings may give one operator. Only the endpoint of
a path has to lift to a reachable device. For a second bit chart the
probability of a single test and its complement suffice on a spanning set.
-/
namespace FromAxioms
noncomputable section
open Set StateCount Laboratory SourceNode Reconstruction

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Group G] [TopologicalSpace G] {ρ : G →* (V →L[ℝ] V)} {S : Set V}

/-- A10 for a separate presentation of the reversible devices. -/
structure SourceNode.A10.named (ρ : G →* (V →L[ℝ] V)) : Prop where
  group : IsTopologicalGroup G
  compact : CompactSpace G
  nearby : LocallyPathConnectedSpace G
  action : Continuous ρ

/-- A6 compares two outcomes of a single binary test on a spanning
calibration set. The chart uses a linear effect and its complement. -/
def SourceNode.A6.chart {A : System} (w : Apart.Weight A) (C : WeightedChart A S) : Prop :=
  ∃ (B : Set A.Space) (p : A.Space → ℝ) (f : Module.Dual ℝ (ℝ × V)),
    B ⊆ Apart.base w ∧ Submodule.span ℝ B = ⊤ ∧
    ∀ x ∈ B, p x ∈ Icc (0:ℝ) 1 ∧ f (C.coords x) = p x ∧
      (C.coords x).1 - f (C.coords x) = 1 - p x

namespace LaboratoryNames

theorem control_lifting (h : A10.named ρ) : LiftPaths ρ := by
  let := h.group
  let := h.compact
  let := h.nearby
  exact ControlAssumptions.lift_of_local_paths ρ h.action

theorem paths {I : Type*} (sector : V → I) (reach : A11 ρ S sector) (h : A10.named ρ) :
    BitCoords.PurePaths ρ S :=
  paths_of_sector sector reach (control_lifting h)

theorem weight {A : System} {w : Apart.Weight A} {C : WeightedChart A S}
    (h : A6.chart w C) : (WeightedReachability.weight C).total = w.total := by
  obtain ⟨B,p,f,base,spans,tests⟩ := h
  apply LinearMap.ext_on spans
  intro x hx
  obtain ⟨_,yes,no⟩ := tests x hx
  change (C.coords x).1 = w.total x
  rw [(base hx).2]
  linarith

theorem weight_calibration {F : ℕ → System} {T : Laboratory.Tomography F}
    {L : Labs T} {C : WeightedChart (F 2) S}
    (h : A6.chart (L.tests 2).weight C) : Calibrated T L C :=
  (LaboratoryCalibration.calibration_iff C _).mpr (weight h)

end LaboratoryNames
end
end FromAxioms
