import math.SchwingerTube
import math.SchwingerBoxes
import math.JointFields

/-!
# The four-point function with three independent time differences

Each of the four fields has its own slab width and Schwartz profile.
The first is reflected. Omitting fields leaves the corresponding time
intervals in the chain, so every pairing uses the same three variables.
-/
namespace Theory.SchwingerProfiles
open Filter Topology
open BulkDistribution (Plane Test)

open ChainFields (sources single)

open PlaneReflection (reflect)
open ThreePackets (shift)
open JointFields (Block)

open SchwingerTube (Continues)

noncomputable section

abbrev Gaps := Fin 3 → ℝ

structure Profile where
  width : Fin 4 → ℝ
  pos : ∀ i, 0 < width i
  f : ∀ i, sources (width i)

variable (P : Profile) (σ : Fin 4 → Bool) {t : ℝ}

def positions (s : Gaps) : Fin 4 → Test :=
  ![reflect (P.f 0).val,shift (s 0) (P.f 1).val,
    shift (s 0 + P.width 1 + s 1) (P.f 2).val,
    shift (s 0 + P.width 1 + s 1 + P.width 2 + s 2) (P.f 3).val]

def block {d : ℝ} (f : sources d) (b : Bool) : Block d :=
  if b then ⟨single f,ChainFields.fits f⟩ else JointFields.empty d

def slot (i : Fin 4) := block (P.f i) (σ i)

def slabs : List (ScalarChain.Slab (Fin 3)) :=
  [JointFields.slab 0 (P.pos 1) (slot P σ 1),JointFields.slab 1 (P.pos 2) (slot P σ 2)]

def mask (S : Finset (Fin 4)) (i : Fin 4) : Bool := decide (i ∈ S)

end
end Theory.SchwingerProfiles
