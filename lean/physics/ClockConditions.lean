import physics.Axioms
import math.ClockBases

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

end
end Theory.Axioms
