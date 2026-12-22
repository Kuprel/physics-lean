import math.CornerGrid

/-!
# Finite tests for the comparison away from the self-dual point

A single mesh with certified errors suffices. Conversely, a strict
maximum with a continuous lowest level on the closed band will pass
every sufficiently fine mesh with errors tending to zero. Neither the
variation bound nor the input data on the mesh are postulated in U30.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Topology Metric

def lowest (S : ℂ → Set ℝ) (d : ℂ → ℝ) := ∀ τ, chamber τ → IsLeast (S τ) (d τ)

end
end Theory.SelfDualCorner
