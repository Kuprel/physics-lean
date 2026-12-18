import math.StaticExperiments
import math.PhysicalInputs
import math.PremiseLinks

/-! # What the propagation, spectrum and static experiments imply -/
namespace Theory.PhysicalConsequences
open StaticExperiments Filter Set Topology
open scoped NNReal
noncomputable section

/-- A lower bound gives a sharp spectral edge. For nonempty data it is
approached at every positive resolution, and closed data contain it. -/
theorem sharp_edge {s : Set ℝ} (h : BddBelow s) :
    (∀ x ∈ s, sInf s ≤ x) ∧ (s.Nonempty →
      IsGLB s (sInf s) ∧ (∀ ε : ℝ, 0 < ε → ∃ x ∈ s, x < sInf s + ε) ∧
        (IsClosed s → IsLeast s (sInf s))) := by
  refine ⟨fun _ hx => csInf_le h hx, fun ne => ?_⟩
  exact ⟨isGLB_csInf ne h, fun _ hp => exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ hp),
    fun closed => ⟨closed.csInf_mem ne h, (isGLB_csInf ne h).1⟩⟩

variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

open PhysicalInputs
variable {ι : Type*} (g : ι → ℝ)

/-- Explicit physical input. If the candidate channel decouples from
all species then it cannot produce this observed tail. -/
def StaticResponse : Prop :=
  (∀ i, g i = 0) → ∀ᶠ r in atTop, T.bare T.pair r = 0

def ConnectedSpecies (meet : ι → ι → Prop) : Prop :=
  ∀ i j, Relation.EqvGen meet i j

def CollisionTests (meet : ι → ι → Prop) : Prop :=
  ∀ i j, meet i j → Collision (g i) (g j)
end
end Theory.PhysicalConsequences
