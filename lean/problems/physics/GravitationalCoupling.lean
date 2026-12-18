import math.GravitationalCoupling
import physics.StaticCalibration

/-!
# Testing the gravitational coupling target

The one-source family with energy one isolates the power of the tail.
These are models of the four static clauses only. No conclusion about
models of all the other physical premises is required here.
-/
namespace Problems.GravitationalCoupling
open Theory StaticExperiments Axioms Theory.GravitationalCoupling

/-- Two explicit, otherwise identical static experiments distinguish
the inverse-square law from a slower inverse-linear decay. -/
theorem independent :
    let U := inversePower 2
    let V := inversePower 1
    (A28 U ∧ A29 U ∧ A30 U ∧ A31 U) ∧
    (A28 V ∧ A29 V ∧ A30 V ∧ A31 V) ∧
    gravitationalCoupling (fun _ : Unit => 1) U.bare ∧
    ¬ gravitationalCoupling (fun _ : Unit => 1) V.bare :=
  exponent_undetermined (by decide : 0 < 2) one_pos (by decide)

end Problems.GravitationalCoupling
