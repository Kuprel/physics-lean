import math.StateExtension
import math.StateEffects
import math.Thermal
import math.TreePoles

/-! Boundary cases for the statement review. -/
namespace Theory.StatementScope
open Matrix
open scoped ComplexOrder
set_option autoImplicit false

-- Quantum channels. Preservation of preparations and mixtures alone does not imply complete positivity.
example : StateExtension.Mixtures (StateExtension.trans (Fin 2)) ∧
    ¬ StateExtension.Idle (StateExtension.trans (Fin 2)) :=
  ⟨StateExtension.transpose_states, StateExtension.transpose_fails (by simp)⟩

-- Soft emission. The expansion itself permits a zero coefficient and a regular amplitude.
example : TreePoles.Expansion (fun _ => 0) 0 := by
  constructor
  · simp only [mul_zero]
    exact tendsto_const_nhds
  · refine ⟨0, ?_⟩
    simp only [zero_div, sub_zero]
    exact tendsto_const_nhds

-- P13. Both energies are zero, so every input has the Gibbs mean energy.
-- The second effect vanishes, so no input gives the two Gibbs probabilities.
example :
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![1, 0]
    (∀ i, StateEffects.Effect (P i)) ∧ ∑ i, P i = 1 ∧
    ∀ ρ : Matrix (Fin 1) (Fin 1) ℂ,
      let p := fun i => (ρ * P i).trace.re
      let E : Fin 2 → ℝ := fun _ => 0
      Thermal.meanEnergy E p = Thermal.meanEnergy E (Thermal.gibbs E 1 1) ∧
        p ≠ Thermal.gibbs E 1 1 := by
  intro P
  refine ⟨?_, by simp [P, Fin.sum_univ_two], ?_⟩
  · intro i
    fin_cases i <;> simp [P, StateEffects.Effect, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  · intro ρ p E
    refine ⟨by simp [Thermal.meanEnergy, E], fun h => ?_⟩
    have pos := Thermal.gibbs_pos E 1 1 1
    rw [← h] at pos
    simp [p, P] at pos

end Theory.StatementScope
