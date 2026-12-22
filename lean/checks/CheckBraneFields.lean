import math.D3Fields
import math.D3Projector
import math.D3Subtraction
import math.D3Center
import math.UnsolvedTargets

/-!
# Independent signed moves, center constraint and closed probes
-/
namespace BraneFieldChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Giant Theory.Giant.Sea MatrixOscillator
open scoped Classical

theorem compare (n : ℕ) :
    UnsolvedTargets.duality (groundState (n+2)) (empty (n+2))
      (HamiltonianDictionary.action (Sea.flow (n+2))) (HamiltonianDictionary.action (matrixFlow (n+2)))
      (FieldGraph.probe response) (FieldGraph.probe matrixState)
      (functional (N := n+2)) (matrixZ (n := n+2)) :=
  Sea.dictionary (n+2)

theorem charge_two (n : ℕ) :
    ∃ x : Positive (n+2), x ∈ Set.range (inclusion partner_positive) ∧
      x ∉ sector (n+2) ∧ ‖x‖ = 1 := by
  let j : Slot (n+2) := ⟨2,by omega⟩
  have h : scalarPartner j := (partner_iff j).mpr le_rfl
  let a := oneIndex j (partner_positive j h)
  refine ⟨single j (partner_positive j h),(one_hit partner_positive j _).mpr h,?_,
    BosonLevels.orthonormal.1 _⟩
  change BosonLevels.basis a ∉ sector (n+2)
  rw [basis_test]
  exact fun e => one_ne_zero (show (1:ℕ) = 0 from congrArg Sigma.fst e)

theorem exact_projection {N : ℕ} [NeZero N] (x : Table N) :
    ∃ m, (fall N 1 ^ (m+1)) x = 0 ∧
      (Sea.remove N (signal N x)).val = signal N (eliminate N m x) :=
  terminates x

#print axioms total_weight
#print axioms center_test
#print axioms charge_two
#print axioms rise_formula
#print axioms fall_formula
#print axioms Sea.complete
#print axioms Sea.gram
#print axioms constraint
#print axioms subtract
#print axioms exact_projection
#print axioms action_signal
#print axioms annihilate_formula
#print axioms word_matrix
#print axioms field_domains
#print axioms compare
#print axioms Sea.normalized
#print axioms Sea.unique

end
end BraneFieldChecks
