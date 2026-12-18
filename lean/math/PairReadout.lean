import math.CompleteReadouts

/-!
# The agreement face of a pair from two ordinary omissions

Order the four readout cells as 01, 10, 00, 11. First omit 01 and
then omit the restriction of 10 to that three-level face. This determines
an embedding of the bit without asking for a separate face identification
for the coarse-grained disagreement test.
-/
namespace Theory.PairReadout
noncomputable section
open Set StateCount CompleteReadouts ModelOperations QuantumTheory

variable {F : ℕ → StateCount.System} (O : Family F)

/-- The two cross outcomes precede the equal outcomes. -/
def order : Fin 4 ≃ Fin 2 × Fin 2 :=
  ((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans (@finProdFinEquiv 2 2).symm
end
end Theory.PairReadout
