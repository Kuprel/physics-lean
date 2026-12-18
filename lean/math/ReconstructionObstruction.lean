import math.IdentityControls
import math.JointOutcomes
import math.MatrixLabs

/-!
# Why continuous reversibility must cover all pure states

Use the usual density matrices, all effects and the ordinary tensor
table for every system. Give the controls only the identity at each
size and fix the label to be the state coordinate. This is a choice of
data permitted by sectorwise reachability. In particular the omissions
range over *all* complete distinguishing readouts, and the experiments
use the very preparations and tests on which reconstruction fails.
-/
namespace Theory.ReconstructionObstruction
noncomputable section
open Set Matrix StateCount Reconstruction Laboratory StaticExperiments ManyTables
open QuantumCone QuantumOperations MatrixLabs IdentityControls
open scoped ComplexOrder Kronecker NNReal

/-- The fixed neutral pair has unit radii. Every screen halves the
positive signal. The response is proportional to the inverse distance. -/
def neutral : StaticTest Unit Unit where
  pair := ()
  sourceCharge _ := 0
  probeCharge _ := 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius _ := 1
  probeRadius _ := 1
  bare _ r := r⁻¹
  screened _ _ r := r⁻¹ / 2
  admissible _ _ _ := True
end
end Theory.ReconstructionObstruction
