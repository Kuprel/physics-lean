import math.CHSHLocal

/-!
# The extraction and its four effective measurements
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def left : Side (Bits H) where
  Z := zGate
  X := xGate
  zz u := by apply ext <;> simp [z_apply]
  xx _ := rfl

end
end Theory.Rigidity
