import math.PairOperators
import math.JointOutcomes

/-!
# The two nested faces used to extend a pair change

Take a complete recorded readout in order 00, 01, 10, 11. Drop 00,
then drop either 01 or 11 on that same three-level face. A15 and A16
identify the two images and A17 extends changes through both inclusions.
A18 for a control preserving only the final face is kept explicit.
-/
namespace Theory.PairOmissions
noncomputable section
open Set StateCount CompleteReadouts QuantumTheory ThreeDimensions SwapCnot
open Turns ModelOperations

variable {F : ℕ → StateCount.System} (O : Family F)

def reorder {n : ℕ} (Q : Complete (O n) n) (σ : Equiv.Perm (Fin n)) : Complete (O n) n where
  x i := Q.x (σ i)
  p i := Q.p (σ i)
  state _ := Q.state _
  test _ := Q.test _
  exact_on i j := by simp only [Q.exact_on,σ.injective.eq_iff]
  total x hx := (Equiv.sum_comp σ (fun i => Q.p i x)).trans (Q.total x hx)

local notation "p" => pole 2

section Axes
open Laboratory Reconstruction BitCoords PairTables TwoBits PairFromModel
open scoped Matrix.Norms.Elementwise

def axis (i : Fin 2) := if i = 0 then p else -p
end Axes
end
end Theory.PairOmissions
