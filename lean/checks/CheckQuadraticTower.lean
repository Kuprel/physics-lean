import math.LinearPairObstruction
import math.PairWindow
import math.PairScattering

/-!
# Regression checks for the exact quadratic occupation operator
-/
namespace QuadraticTowerChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.MatrixOscillator Theory.MatrixOscillator.TraceBasis
open Theory.MatrixOscillator.PairMode BosonLevels

theorem second_step :
    ‖amplitude (n := 2) (by decide) 1‖^2 = 20 ∧
    linearRate (n := 2) (by decide) (config (by decide) 1)^2 = 12 := by
  rw [amplitude_norm,linearRate,pairs,Real.sq_sqrt (by positivity)]
  norm_num [ladderStep,adjointDim]

theorem spectator :
    rate (n := 3) (by decide) (oneMode ⟨1,by decide⟩)^2 = 28 := by
  rw [rate,Real.sq_sqrt (step_pos _ _).le,elementary]
  have e : oneMode (n := 3) ⟨1,by decide⟩ (pair (by decide)) = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  rw [e]
  norm_num [step,size,adjointDim]

theorem actual_matrix_step :
    (modeState (n := 2) (by decide) 1,(Real.sqrt 20:ℂ) • modeState (by decide) 2) ∈
      (FieldGraph.field matrixState (up (by decide))).graph := by
  have e : amplitude (n := 2) (by decide) 1 = (Real.sqrt 20:ℂ) := by
    rw [amplitude,rate,pairs,energy]
    norm_num [step,adjointDim]
  rw [← e]
  exact mode_step _ _

#print axioms PairMode.closed_correspondence
#print axioms PairMode.fields_match
#print axioms PairMode.generators_match
#print axioms PairMode.quadratic_duality
#print axioms PairMode.pulse_duality
#print axioms PairMode.wave_match
#print axioms PairMode.tower_particle
#print axioms PairMode.no_free_creation
#print axioms PairMode.dilute_iff
#print axioms PairMode.matrix_window

end
end QuadraticTowerChecks
