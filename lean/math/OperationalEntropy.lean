import math.SourceReconstruction
import math.StrongSubadditivity
import math.Entanglement
import math.Thermal

/-!
# Information bounds for the original laboratory preparations

Use the same measured experiments as Reconstruction.quantum_theory. No coordinates
or density operators for the reconstructed systems are supplied. A choice of
labels on a complete measurement specifies a tensor factorization for the
entropy inequalities. The claims hold for every such choice.
-/
namespace Theory.OperationalEntropy
open Matrix StateCount Laboratory Symmetries BitCoords PairTables Reconstruction
  QuantumTheory ModelOperations StateAutomorphisms
  Shannon Entanglement Composite Universal MeasureTheory StrongSubadditivity
open scoped ComplexOrder Kronecker
noncomputable section

variable {N : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

def label (e : A ≃ Fin N) (X : M) := X.submatrix e e

omit [DecidableEq A] in
theorem labeled {X : M} (h : X ∈ densities (Fin N)) (e : A ≃ Fin N) :
    label e X ∈ densities A :=
  ⟨h.1.submatrix e, (trace_relabel e X).trans h.2⟩
end
end Theory.OperationalEntropy
