import math.PairDictionary
import math.PairLadder
import math.DrivenDictionary
import math.TraceSurvival

/-!
# Direct quadratic pulses on the tower

The occupation problem has its own strong solution, defined before
comparison. Its vacuum functional and time-dependent state match
the matrix and alternating-oscillator solutions.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis BosonLevels FieldGraph HamiltonianDictionary Squeezing
variable {n : ℕ} (h : 2 ≤ n)

theorem tower_realized :
    Realized (towerFlow n) ((weights h).operator true).graph ((weights h).operator false).graph
      (basis 0) := by
  rw [← tower_start h]
  exact (tower_ladder h).realized (tower_spacing h)

def towerPulse := functional (tower_realized h)

theorem tower_response {J : Pulse} {a b : ℝ} (c : Covers J a b) :
    towerPulse h J = factor (adjointDim n) (interaction J.val) a b := by
  apply (functional_spec (tower_realized h) J).unique _ (weights h).adjoints
  rw [← tower_start h]
  exact (tower_ladder h).scatters (tower_spacing h) c

theorem tower_survival (r : ℝ) : ‖towerPulse h (resonant r)‖^2 = survival n r := by
  rw [tower_response h (resonant_cover r), resonant_probability]
  rfl

theorem tower_zero : towerPulse h silent = 1 := by
  rw [tower_response h (a := 0) (b := 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩,factor_initial]

variable [NeZero n]

theorem tower_matrix (J : Pulse) : towerPulse h J = matrixPulse h J := by
  obtain ⟨_,_,_,c⟩ := covers J
  rw [tower_response h c,matrix_response h c]

theorem tower_particle (J : Pulse) : towerPulse h J = particlePulse h J :=
  (tower_matrix h J).trans (pulse_match h J)

theorem driven_match (J : ℝ → ℂ) (ψ : ℝ → TowerSpace n) :
    Driven (towerFlow n) ((weights h).operator true).graph ((weights h).operator false).graph J ψ ↔
      Driven (matrixFlow n) (field matrixState (up h)).graph (field matrixState (down h)).graph
        J (fromTower n ∘ ψ) :=
  driven_iff (generators_match n) (fields_match h true) (fields_match h false) J ψ

theorem wave_match {J : ℝ → ℂ} (hJ : Continuous J) (a t : ℝ) :
    fromTower n (wave (adjointDim n) (towerLevel h) J a t) =
      wave (adjointDim n) (matrixLevel h) J a t := by
  have x := (driven_match h J _).mp ((tower_ladder h).driven (tower_spacing h) hJ a)
  have y := (matrix_ladder h).driven (matrix_spacing h) hJ a
  apply congrFun (x.unique y (matrix_ladder h).toAdjoints (a := a) _) t
  rw [Function.comp_apply,wave_initial _ _ _ hJ,wave_initial _ _ _ hJ,tower_start,on_empty,
    matrix_start]

theorem pulse_duality :
    CyclicDictionary.Duality (basis (0 : Counts n)) (empty n)
      (action (towerFlow n)) (action (matrixFlow n))
      (fun a => towerProbe h a) (fun a => matrixProbe h a)
      (towerPulse h) (matrixPulse h) :=
  ⟨fromTower n,on_empty n,tower_time,probe_match h,tower_matrix h⟩

end
end Theory.MatrixOscillator.PairMode
