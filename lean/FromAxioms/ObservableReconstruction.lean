import FromAxioms.BinaryDiscrimination
import FromAxioms.ObservableControls

/-!
# Reconstruction on the actual operator image

Keep the same preparations, laboratory tests, pair devices and register
data. A10 supplies compactness of the observed one-bit actions. A11 gives
paths there directly, so the proof needs no topology on the device names.
-/

namespace FromAxioms.ObservableReconstruction
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables ObservableControls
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

variable {I : Type*} (label : V → I) (a11 : SourceNode.A11 ρ S label)
  (D : Dynamics L)
  (a12 : SourceNode.A12 (observed D 2))
  (cal : UnitOnBase (L.tests 2).weight C)
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L))
  (locality : LocalChanges C (Laboratory.pair L) shape.2 A ρ)

/-- The same model works with either proof of the unique sure-yes property. -/
def model (yes : BitAxioms.SureYesIsUnique S) : Model σ S F H where
  cont v := (continuous_action ρ (invariant ρ stable)).clm_apply continuous_const
  compact := shape.1
  convex := convex_of_image (A := F 2) C.coords C.image
  inside := shape.2
  stable g := by
    obtain ⟨h,eq⟩ := (same_actions ρ (invariant ρ stable)).subset (mem_range_self g)
    rw [← eq]
    exact stable h
  paths := (ObservableControls.reconstruction ρ (invariant ρ stable) label a11).2
  unique := yes
  tables := tables L
  faces := faces
  chart := C
  positive := positive_of_approximation T L C D a12.approx cal
  shared := same
  action := A
  local_changes := local_changes ρ C shape stable A locality

variable (rem : TestExtension.Subspaces (observed D))

local notation "M₀" => model ρ C shape stable A label a11 D a12 cal faces same locality
  (BinaryDiscrimination.sure_yes D C a12 cal rem)

/-- All levels are reconstructed for the original laboratory family. -/
theorem quantum_theory (a10 : SourceNode.A10 ρ)
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : SourceNode.A13 (tables L) (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N := by
  let _ := ObservableControls.compact ρ (invariant ρ stable) shape a10
  let _ := topological_group ρ (invariant ρ stable) shape
  exact TestExtension.reconstruct (observed D) M₀ rem (fun N _ => ⟨(L.tests N).weight,rfl⟩)
    extend paths wire idle

end
end FromAxioms.ObservableReconstruction
