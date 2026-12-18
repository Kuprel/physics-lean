import math.SectorReadings
import physics.BinaryDiscrimination
import physics.ControlAssumptions

namespace Theory.SectorReadings
noncomputable section
open Set Metric Symmetries Reconstruction

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} (label : V → I)

open StateCount Laboratory

/-- The resolution input concerns sector labels alone. Uniqueness of
the sure-yes state follows from the family's readout and omission rules. -/
theorem laboratory [FiniteDimensional ℝ V] {F : ℕ → StateCount.System}
    {T : Tomography F} {L : Labs T} (C : WeightedChart (F 2) S) (D : Dynamics L)
    (shape : FiniteShape S) (a6 : Axioms.BitCompleteness (observed D 2))
    (cal : UnitOnBase (L.tests 2).weight C)
    (rem : BinarySubspaces.ZeroFaces (observed D)) (read : Resolved S label)
    (move : ∃ a ∈ S.extremePoints ℝ, ∃ b ∈ S.extremePoints ℝ, a ≠ b ∧ label a = label b) :
    ConstantLabel (S.extremePoints ℝ) label := by
  obtain ⟨a,ha,b,hb,ne,eq⟩ := move
  have yes := BinaryDiscrimination.sure_yes D C a6 cal rem
  exact from_pair label shape (convex_of_image (A := F 2) C.coords C.image) yes read ha hb ne eq
end
end Theory.SectorReadings
