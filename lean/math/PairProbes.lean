import math.PairRecords
import math.Reconstruction
import math.CompleteReadouts

namespace Theory.PairRecords
noncomputable section
open Set StateCount Laboratory Reconstruction CompleteReadouts WeightedReachability
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) (X : Complete (observed D 2) 2)

local notation "B" => StateCount.System.Space (F 2)
local notation "P" => StateCount.System.Space (F 4)

abbrev probes (L : Labs T) := preparationBasis (L.tests 4).weight

theorem prepared (i) : probes L i ∈ (observed D 4).states :=
  preparationBasis_mem (L.tests 4).weight i

def cell (i j : Fin 2) : Module.Dual ℝ P :=
  TensorProduct.dualDistrib ℝ B B (X.p i ⊗ₜ[ℝ] X.p j) ∘ₗ (Laboratory.pair L).table

end
end Theory.PairRecords
