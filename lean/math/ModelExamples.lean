import math.ChartDevices
import math.GradedOrdering
import math.QuantumChanges
import math.QuantumExample
import math.SphereRecovery

/-!
# Models for two reconstruction and field theorems

The ordinary quantum model meets the hypotheses of `SphereRecovery.pair_states` in every
compatible chart. One fermion mode on 2 × 2 matrices is a contraction structure for
`Diagrams.time_ordered_wick` whose contraction is not zero.
-/
namespace Theory.ModelExamples
open Matrix Theory Theory.QuantumSystems Theory.QubitFromModel Theory.PairFromModel
open Theory.ThreeDimensions Theory.TwoBits Theory.Turns Theory.QuantumOperations
open scoped ComplexOrder
noncomputable section

/-- Every pure state of the quantum model can be reached in every compatible chart. -/
theorem quantum_reaches {K : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (Coord 2 → ℝ)}
    (hk : Coordinates model K) : Reaches (model.states K) (model.changes K) := by
  rw [ChartDevices.states hk, ChartDevices.changes hk]
  exact QuantumChanges.quantum_reaches

/-- The recovery of the two-bit states applies to the ordinary quantum model. -/
theorem quantum_pair : ∃ K : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates model K ∧
    (model.states K = qubitPairs ∨
      localPair 1 (aboutPole !![1, 0; 0, -1]) '' model.states K = qubitPairs) :=
  SphereRecovery.pair_states model (fun _ hk => ChartDevices.extend hk)
    fun _ hk => quantum_reaches hk

/-- One fermion mode. The two labels name its lowering and its raising operator. -/
def mode : Diagrams.Free Bool (Matrix (Fin 2) (Fin 2) ℂ) where
  odd _ := true
  create b := if b then !![0, 0; 1, 0] else 0
  destroy b := if b then 0 else !![0, 1; 0, 0]
  vacuum := Matrix.entryLinearMap ℂ ℂ 0 0
  unit := by simp
  left b x := by
    cases b
    · simp
    · simp [Matrix.vecMul, dotProduct]
  right x b := by cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  c a b := if !a && b then 1 else 0
  relation a b := by
    cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Diagrams.swap, Matrix.mul_apply, Fin.sum_univ_two]

/-- Lowering after raising has vacuum value one, so the contraction is not zero. -/
theorem mode_contracts : mode.c false true = 1 ∧ mode.expect [false, true] = 1 := by
  refine ⟨rfl, ?_⟩
  simp [Diagrams.Free.expect, Diagrams.Free.word, Diagrams.Free.field, mode]

end
end Theory.ModelExamples
