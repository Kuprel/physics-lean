import math.GravitationalCoupling
import physics.StaticCalibration

/-!
# Independence of inverse-square decay from the static conditions

The one-source family with energy one isolates the power of the tail.
These are models of the four static clauses only. No conclusion about
models of all the other physical premises is required here.
-/
namespace Problems.GravitationalCoupling
open Theory StaticExperiments ExperimentalConditions Theory.GravitationalCoupling

/-- Two explicit, otherwise identical static experiments distinguish
the inverse-square law from a slower inverse-linear decay. -/
theorem independent :
    let U := inversePower 2
    let V := inversePower 1
    (E1 U ∧ E2 U ∧ E3 U ∧ E4 U) ∧
    (E1 V ∧ E2 V ∧ E3 V ∧ E4 V) ∧
    gravitationalCoupling (fun _ : Unit => 1) U.bare ∧
    ¬ gravitationalCoupling (fun _ : Unit => 1) V.bare :=
  exponent_undetermined (by decide : 0 < 2) one_pos (by decide)

end Problems.GravitationalCoupling
