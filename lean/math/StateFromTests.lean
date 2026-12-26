import Mathlib
import math.Irreducible

/-!
# State representation from a reference bit

The tested system S, reference bit B and composite J start as abstract types.
Only the bit has a finite determining list of tests. In particular S has no
separation axiom and J has no assumed product preparations.

We use a bit that can actually be prepared alongside the system. Marginals
are maps to the local state types. Each test names a binary event, including
events grouped from local readouts. For events e,f write p, b for the two
marginal probabilities and q for the joint probability. The four entries
are q, p-q, b-q and (1-p)-(b-q). The last two bounds in Experiment express
exactly their nonnegativity.
-/

namespace Theory.StateFromTests
open Set
noncomputable section

structure Experiment (S B J T U : Type*) where
  left : J → S
  right : J → B
  read : S → T → ℝ
  bit : B → U → ℝ
  both : J → T → U → ℝ
  probLeft : ∀ s e, read s e ∈ Icc (0:ℝ) 1
  probBit : ∀ b f, bit b f ∈ Icc (0:ℝ) 1
  yes : ∀ z e f, both z e f ∈ Icc 0 (read (left z) e)
  no : ∀ z e f, bit (right z) f - both z e f ∈ Icc 0 (1 - read (left z) e)

variable {S B J T U : Type*} (E : Experiment S B J T U)

variable {n : ℕ} (tests : Fin n → U)

def coords (b : B) : Fin n → ℝ := fun i => E.bit b (tests i)
end
end Theory.StateFromTests
