import math.BilocalPulses
import math.BilocalDynamics

/-!
# Two realizations of the driven finite-colour dictionary

The same unitary that matches all finite words also intertwines the
two closed operator graphs for every pair. Here the source functionals
in the dictionary are specified by strong solutions for the quadratic
source. Only a single eigenmode is being driven.
-/
namespace Theory.BilocalSource
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies HamiltonianDictionary
open PacketFamily (Act Stationary state flow space transition)

variable {D : ℕ} {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {x : I → H} {α : Act I} {i : I}
  (d : 0 < D) (s : Stationary α x) (a : Mode α x i)

def leftAnswer := response (existence d (realize_collective d x) (stationary_collective D s) a)

def rightAnswer := response (existence d (realize_boundary d x) (stationary_boundary D s) a)

theorem equality (J : Squeezing.Pulse) : leftAnswer d s a J = rightAnswer d s a J :=
  coincide d (realize_collective d x) (realize_boundary d x)
    (stationary_collective D s) (stationary_boundary D s) a _ _ J

theorem survival (u : ℝ) :
    ‖leftAnswer d s a (Squeezing.resonant u)‖^2 = (Real.cosh u ^ D)⁻¹ ∧
    ‖rightAnswer d s a (Squeezing.resonant u)‖^2 = (Real.cosh u ^ D)⁻¹ :=
  ⟨probability d (realize_collective d x) (stationary_collective D s) a _ u,
    probability d (realize_boundary d x) (stationary_boundary D s) a _ u⟩

set_option maxHeartbeats 600000 in
theorem comparison :
    UnsolvedTargets.duality (state (collective D x) vac) (state (boundary D x) vac)
      (action (flow (stationary_collective D s))) (action (flow (stationary_boundary D s)))
      (fun p => transition (collective D x) p) (fun p => transition (boundary D x) p)
      (leftAnswer d s a) (rightAnswer d s a) := by
  have e := (SingletFamilies.unitary D s).choose_spec.1
  exact ⟨_,e vac,PacketFamily.time (stationary_collective D s)
    (stationary_boundary D s) e,PacketFamily.observables e,equality d s a⟩

end
end Theory.BilocalSource
