import physics.Axioms
import math.ClockBases
import math.QubitClock
import math.ClockRealization

/-!
# The measurable part of a clock experiment

Spanning is supplied separately by tomography and preparation data.
Measurability on a finite set of probes is equivalent to measurability
of the observed readings once those spaces span.
-/
namespace Theory.Axioms
open ModelOperations Clock Submodule
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {g : ℝ → Module.End ℝ V}

theorem A25.of_continuous {f : ℝ → ℝ} (cont : Continuous f) : A25 f :=
  cont.measurable

theorem A25.constant (f : Module.End ℝ V) : A25.readings O (fun _ => f) :=
  fun _ _ _ _ => measurable_const

theorem A25.of_finite (h : FiniteReadings O g) : A25.readings O g :=
  fun x _ e _ => h.all x e

variable [FiniteDimensional ℝ V]
theorem A25.finite_of_readings (sp : span ℝ O.states = ⊤) (st : span ℝ O.effects = ⊤)
    (h : A25.readings O g) : FiniteReadings O g :=
  FiniteReadings.of_readings sp st h

theorem A25.finite_iff (sp : span ℝ O.states = ⊤) (st : span ℝ O.effects = ⊤) :
    A25.readings O g ↔ FiniteReadings O g :=
  ⟨A25.finite_of_readings sp st,A25.of_finite⟩

section QubitExamples
open QuantumOperations QubitClock Real

/-- The two laws are independent on a common, fully identified quantum
system. In either counterexample the observed intervals have no continuous
Hamiltonian implementation in the specified chart. -/
theorem independent_clock_laws :
    let Q := family 2
    let C := chart (Equiv.refl (Fin 2))
    Identifies Q C ∧
      (∃ D : ℝ → Q.changesˣ, A22 (readings D) ∧
        ¬ A25.readings Q (fun t => operator Q (interval D 0 t)) ∧
        ¬ ∃ W H, Solution Q D C W H) ∧
      (∃ D : ℝ → Q.changesˣ, A25.readings Q (fun t => operator Q (interval D 0 t)) ∧
        ¬ A22 (readings D) ∧ ¬ ∃ W H, Solution Q D C W H) := by
  have hc := identifies_chart (Equiv.refl (Fin 2))
  refine ⟨hc, ?_, ?_⟩
  · obtain ⟨f,q,flip⟩ := irregular_time
    have no : ¬ A25.readings (family 2)
        (fun t => operator (family 2) (interval (path f) 0 t)) := by
      intro m
      exact fringe_not_measurable q flip ((fringe_iff f).mpr ((QubitClock.measurable_iff f).mp m))
    exact ⟨path f, stationary f, no, fun sol =>
      no (((solution_iff _ (by decide) hc).mp sol).2)⟩
  · exact ⟨path (fun t => π*t^2), fun x hx e he =>
      (regular (by fun_prop) x hx e he).measurable, accelerating, fun sol =>
        accelerating (((solution_iff _ (by decide) hc).mp sol).1)⟩
end QubitExamples

end
end Theory.Axioms
