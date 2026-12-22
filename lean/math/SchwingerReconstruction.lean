import math.SchwingerSpace
import math.SchwingerMixing
import math.SchwingerEdge

/-!
# Massive dynamics from the joint Schwinger functions

The same weak interval and state give both the Euclidean axioms and the
completed ordered-test Hilbert space. The continuation here concerns an
arbitrary relative displacement of two blocks. General multitime
boundary values and local Minkowski fields remain separate questions.
-/
namespace Theory.SchwingerReconstruction
open Filter Topology MeasureTheory
open BulkDistribution (Plane)

open SchwingerFunctions (value)
open SchwingerBlocks (pair)
open SchwingerShift (source)

open scoped InnerProductSpace
noncomputable section

def SelfAdjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F : HeatGenerator.Flow E) : Prop :=
  IsSelfAdjoint (HeatGenerator.H F)

end
end Theory.SchwingerReconstruction
