import math.QuantumCone
import math.LocalTomography

namespace Theory.QuantumCone

open Set Submodule Matrix
open scoped TensorProduct Kronecker ComplexOrder
open Theory.StateCount

noncomputable section

/-! ## The count applied to quantum theory -/

/-- **local tomography and product preparations, named apart.** For each pair of quantum systems the table
of `quantumTables` is local tomography (`StateCount.LocalTomography`), and product
preparations (`StateCount.ProductPreparations`) hold for it. This is the quantum
counterpart of `StateCount.classical_meets_parts`. -/
theorem quantum_meets_parts (a b : ℕ) :
    ∃ T : LocalTomography (quantumSystem a) (quantumSystem b) (quantumSystem (a * b)),
      ProductPreparations T :=
  ⟨⟨(quantumTables a b).table, (quantumTables a b).separates⟩, (quantumTables a b).prepare⟩
end
end Theory.QuantumCone
