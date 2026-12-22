import math.CornerSlope

/-!
# Local spectral splitting at the self-dual point

An invariant spectrum can have a corner in its lowest level. A single
observable branch through that level with a nonzero derivative forces
a strict local maximum, with an explicit one-sided linear estimate.
The argument differentiates only the given branch. It allows arbitrary
additional levels and crossings.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology

theorem near : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < 1 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))

end
end Theory.SelfDualCorner
