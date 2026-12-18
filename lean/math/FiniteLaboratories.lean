import math.SourceReconstruction

/-!
# Weighted experiments for the finite source theorem

The input family specifies the preparations, tests and reversible devices
to be identified. The only other numerical data here are the total
readings and joint tables. The numbered clauses below give their laws.
No dimension, test completeness, group of gates or matrix chart is supplied.
-/
namespace Theory
noncomputable section
open Set StateCount QuantumTheory Apart Products TestCones Laboratory Reconstruction
open scoped TensorProduct

/-- Numerical readings, with no laws attached. -/
structure FiniteData (F : ℕ → System.{0}) where
  total : ∀ n, Module.Dual ℝ (F n).Space
  table : ∀ a b, (F (a*b)).Space →ₗ[ℝ] (F a).Space ⊗[ℝ] (F b).Space

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

namespace FiniteData

theorem operations_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P Q : ModelOperations.Operations V) (s : P.states = Q.states)
    (e : P.effects = Q.effects) (g : P.changes = Q.changes) : P = Q := by
  cases P
  cases Q
  simp only at s e g
  subst_vars
  rfl
end FiniteData
end
end Theory
