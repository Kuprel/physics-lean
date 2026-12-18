import math.ControlAssumptions
import math.OrderedLaboratories

/-!
# A single omitted outcome and a compact family of settings

Score a test by adding its probabilities on two proposed sure-yes
states and subtracting its probability on a sure-no state. If the
score can approach two, one setting must attain two. For a rotated
one-level readout this forces the two states to coincide.
-/
namespace Theory.RotatedReadout
noncomputable section
open Set ModelOperations BitTestLimits

variable {V W D : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : Operations V) (R : Operations W)

def score (x y z : W) : Module.Dual ℝ W →ₗ[ℝ] ℝ :=
  LinearMap.applyₗ x + LinearMap.applyₗ y - LinearMap.applyₗ z
end
end Theory.RotatedReadout
