import math.Reconstruction
import math.BinaryDiscrimination
import math.ObservableControls

/-!
# Reconstruction on the actual operator image

Keep the same preparations, laboratory tests, pair devices and register
data. The observed one-bit actions have compact image. Paths in this
image can be used without a topology on the device names.
-/

namespace Theory.ObservableReconstruction
noncomputable section
open Set StateCount Reconstruction PairTables ObservableControls
open Symmetries QubitFromModel ThreeDimensions PairFromModel QuantumTheory

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [Group H] {S : Set V}
  (ρ : G →* (V →L[ℝ] V))

omit [FiniteDimensional ℝ V] in
theorem invariant (stable : ∀ g, ρ g '' S ⊆ S) (g : G) :
    ρ g '' S = S := by
  refine Subset.antisymm (stable g) ?_
  intro x hx
  refine ⟨ρ g⁻¹ x,stable _ (mem_image_of_mem _ hx),?_⟩
  change (ρ g * ρ g⁻¹) x = x
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl
end
end Theory.ObservableReconstruction

namespace Theory.ObservableReconstruction
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables ObservableControls
open Symmetries QubitFromModel ThreeDimensions PairFromModel QuantumTheory

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [Group H] {S : Set V}
  (ρ : G →* (V →L[ℝ] V))

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (C : WeightedChart (F 2) S) (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S)
  (A : PairAction C (Laboratory.pair L) H)

local notation "σ" => action ρ (invariant ρ stable)

/-- Replacing a device by its action leaves all pair equations unchanged,
even for a representation with nontrivial kernel. -/
theorem local_changes (locality : LocalChanges C (Laboratory.pair L) shape.2 A ρ) :
    LocalChanges C (Laboratory.pair L) shape.2 A σ := by
  intro g h
  have rep (u : realized ρ (invariant ρ stable)) : ∃ k, ρ k = σ u :=
    (same_actions ρ (invariant ρ stable)).subset (mem_range_self u)
  obtain ⟨a,ha⟩ := rep g
  obtain ⟨b,hb⟩ := rep h
  obtain ⟨k,hk⟩ := locality a b
  refine ⟨k,fun z => ?_⟩
  rw [hk]
  unfold liftChange
  rw [ha,hb]

end
end Theory.ObservableReconstruction
