import math.StaticExperiments
import math.PhotonFromStability

/-!
# What the source predicates determine about a free photon

Assume a spectral lower bound. For a variational model each trial energy,
including a common vacuum offset, must majorize some spectral energy.
This comparison is weaker than requiring trials to be eigenstates.
-/
namespace Theory.PhotonSource
noncomputable section
open StaticExperiments PhotonEnergy PhotonStability PhotonFromStability Set Filter Topology

variable {G : Type*} {s : G → Set ℝ} {M g b d u v : ℝ}

/-- One neutral pair with a positive inverse-square signal and a screen
that has no net effect on the source contribution. -/
def pair : StaticTest Unit Unit where
  pair := ()
  sourceCharge := fun _ => 0
  probeCharge := fun _ => 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius := fun _ => 1
  probeRadius := fun _ => 1
  bare := fun _ r => r⁻¹ ^ 2
  screened := fun _ _ r => r⁻¹ ^ 2
  admissible := fun _ _ _ => True
end
end Theory.PhotonSource
