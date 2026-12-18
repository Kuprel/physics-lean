import math.BinaryDiscrimination
import math.ObservableControls

/-!
# Reconstruction on the actual operator image

Keep the same preparations, laboratory tests, pair devices and register
data. A10 supplies compactness of the observed one-bit actions. A11 gives
paths there directly, so the proof needs no topology on the device names.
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
