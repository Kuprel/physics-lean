import math.MatrixControlPaths
import physics.BitTestLimits

namespace Theory.MatrixControlPaths
noncomputable section
open Set Matrix QuantumOperations KadisonWigner StateAutomorphisms Axioms
open scoped ComplexOrder Matrix.Norms.L2Operator

variable (n : ℕ)

theorem closed (hn : 1 ≤ n) : ClosedControls (controls n) :=
  (compact_image n hn).isClosed

/-- A common sector for the entire pure boundary. -/
theorem reversible : PureTransport (controls n) (densities (Fin n)) :=
  fun _ hx _ hy => joined_on_extreme n hx hy

/-- The ordinary matrix bit realizes the revised measurement and
control axioms together. Its available tests include every valid rule. -/
theorem bit : ClosedControls (controls 2) ∧
    PureTransport (controls 2) (densities (Fin 2)) ∧ BitCompleteness (family 2) :=
  ⟨closed 2 (by decide),reversible 2,BitTestLimits.of_all_effects _ (fun _ h => h)⟩
end
end Theory.MatrixControlPaths
