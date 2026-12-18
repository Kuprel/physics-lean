import math.StaticExperiments
import math.PhysicalInputs
import math.PremiseLinks

/-! # What the propagation, spectrum and static experiments imply -/
namespace Theory.PhysicalConsequences
open StaticExperiments Filter Set Topology
open scoped NNReal
noncomputable section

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
