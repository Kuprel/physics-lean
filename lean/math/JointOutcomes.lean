import math.PairRecords

/-!
# From the recorded local tests to the joint readout

The tensor table gives four binary outcome probabilities. A6 for these
actual records supplies every local yes-yes test. Thus appending a bit
and calibrating the pair use the same experimental input.
-/
namespace Theory.JointOutcomes
noncomputable section
open Set StateCount Laboratory Reconstruction Products
open CompleteReadouts WeightedTables
open scoped TensorProduct

def answer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w e : Module.Dual ℝ V) (i : Bool) := if i then e else w - e
end
end Theory.JointOutcomes
