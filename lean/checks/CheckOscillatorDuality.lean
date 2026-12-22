import math.TraceSurvival
import math.UnsolvedTargets

/-!
# Regression checks for the two oscillator dictionaries

These are concrete specializations of the predicate in U23. Neither
specialization identifies its inputs with the full pair in todo.txt.
-/
open Theory Theory.MatrixOscillator Theory.HamiltonianDictionary Theory.FieldGraph
open Theory.Squeezing (resonant silent)
set_option autoImplicit false

namespace OscillatorChecks

theorem graph_sources (n : ℕ) [NeZero n] :
    UnsolvedTargets.duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (probe matrixState) (probe particleState) (matrixZ (n := n)) (particleZ (n := n)) :=
  oscillator_duality n

theorem quadratic_sources (n : ℕ) (h : 2 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    UnsolvedTargets.duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (probe matrixState) (probe particleState) (matrixPulse h) (particlePulse h) := by
  let : NeZero n := ⟨by omega⟩
  exact pulse_duality h

example :
    connected (n := 2) (by decide) (value matrixState) = 48 ∧
    connected (n := 2) (by decide) (value particleState) = 48 := by
  rw [matrix_connected, fermion_connected]
  norm_num [adjointDim]

example {r : ℝ} (hr : r ≠ 0) :
    ‖matrixPulse (n := 2) (by decide) (resonant r)‖^2 ≠
      ‖particlePulse (n := 3) (by decide) (resonant r)‖^2 := by
  rw [Ne, rank_test _ _ hr]
  decide

#print axioms graph_sources
#print axioms quadratic_sources
#print axioms unique_implementation
#print axioms driven_states
#print axioms non_gaussian
#print axioms rank_test
#print axioms pulse_nontrivial
#print axioms pulse_zero

end OscillatorChecks
