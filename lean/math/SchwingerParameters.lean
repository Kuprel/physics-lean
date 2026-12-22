import math.SchwingerWindows
import math.MovingChains
import math.SchwingerDepth

/-!
# Continuous dependence of the connected boundary on the four profiles

At fixed widths and nonnegative extra delays, each profile can vary
linearly in its full Schwartz subspace. Separate linearity passes through
the tube and its boundary. Uniform boundedness gives joint continuity.
-/
namespace Theory.SchwingerParameters
open BulkDistribution (Test)

open ChainFields (sources)
open SchwingerProfiles (Profile Gaps positions)

open ParameterTube (Linear)
open FiniteIdentity (Distribution Represents)

open Filter Topology
noncomputable section

abbrev Probes (d : Fin 4 → ℝ) := ∀ i, sources (d i)

structure Setup where
  width : Fin 4 → ℝ
  pos : ∀ i, 0 < width i
  delay : Gaps
  nonneg : ∀ j, 0 ≤ delay j

variable (a : Setup)

def probes (f : Probes a.width) : Profile := ⟨a.width,a.pos,f⟩

def action (s : Gaps) : Fin 4 → Test →L[ℝ] Test :=
  ![PlaneReflection.reflect,SchwartzMap.compSubConstCLM ℝ (s 0,0),
    SchwartzMap.compSubConstCLM ℝ (s 0 + a.width 1 + s 1,0),
    SchwartzMap.compSubConstCLM ℝ (s 0 + a.width 1 + s 1 + a.width 2 + s 2,0)]

theorem at_position (s : Gaps) (f : Probes a.width) (i : Fin 4) :
    positions (probes a f) s i = action a s i (f i).val := by
  fin_cases i <;> rfl

local instance (r : ℝ) : IsUniformAddGroup (sources r) :=
  IsUniformInducing.isUniformAddGroup (sources r).subtype ⟨rfl⟩

local instance (r : ℝ) : FirstCountableTopology (sources r) :=
  (sources r).isEmbedding_subtype.isInducing.firstCountableTopology

abbrev Inputs (a : Setup) := Probes a.width × FiniteEdge.Test (Fin 3)

end
end Theory.SchwingerParameters
