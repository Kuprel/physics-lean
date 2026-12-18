import math.RegisterModel

/-!
# From recorded outcomes to random post-processing

A deterministic yes/no question about the readout, a choice between
two experiments with a coin, and running a test after an allowed change
suffice. Induct on the outcomes that still use a randomized answer.
-/
namespace Theory.Readout
open Matrix ModelOperations Set
noncomputable section

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
  (O : Operations V) (C : V →ₗ[ℝ] Matrix ι ι ℂ)

/-- Ordinary closure rules for tests. -/
structure Circuits : Prop where
  mix : Convex ℝ O.effects
  before : ∀ g ∈ O.changes, ∀ f ∈ O.effects, f ∘ₗ g ∈ O.effects
end
end Theory.Readout
