import math.ObservedLabs
import physics.SourceReconstruction

namespace Theory.FiniteData
open StateCount QuantumTheory Reconstruction Axioms
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

theorem mixture (n : ℕ) (a1 : WeightedPreparations O d) : A1 (O n) :=
  preparations (weight O d a1 n) _ (a1 n).2.1
end Theory.FiniteData
