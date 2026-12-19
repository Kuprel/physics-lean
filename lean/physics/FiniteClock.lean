import math.FiniteRankClock
import physics.ClockConditions

namespace Theory.FiniteData
noncomputable section
open ModelOperations PartOnePremises Clock Axioms

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  (D : ℝ → O.changesˣ)

theorem clock_shift (span : Submodule.span ℝ O.states = ⊤)
    (sep : ∀ x ∈ O.states, ∀ y ∈ O.states, (∀ e ∈ O.effects, e x = e y) → x = y)
    (same : A20 (readings D)) : TimeShift (interval D) :=
  shift_of_span D span sep same

variable [FiniteDimensional ℝ V]

/-- A single reading requires no tomography. -/
theorem single_reading (x : V) (hx : x ∈ O.states) (e : Module.Dual ℝ V)
    (he : e ∈ O.effects) (same : A20 (readings D))
    (clock : A23 (fun t => e (operator O (interval D 0 t) x))) :
    UniformContinuous fun t => e (operator O (interval D 0 t) x) := by
  refine uniform_probability D x hx e he ?_ clock
  intro a b s
  simpa only [readings, add_zero] using! same s 0 (a,b) (⟨x,hx⟩,⟨e,he⟩)

/-- To identify transformations also on unnormalized vectors, use
spanning preparations and separation on the actual state set. -/
theorem finite_clock_law (span : Submodule.span ℝ O.states = ⊤)
    (sep : ∀ x ∈ O.states, ∀ y ∈ O.states, (∀ e ∈ O.effects, e x = e y) → x = y)
    (same : A20 (readings D))
    (clock : A23.readings O (fun t => operator O (interval D 0 t))) :
    TimeShift (interval D) ∧ interval D 0 0 = 1 ∧
    (∀ s t, interval D 0 (s+t) = interval D 0 s * interval D 0 t) ∧
    ∀ x ∈ O.states, ∀ e ∈ O.effects,
      UniformContinuous fun t => e (operator O (interval D 0 t) x) :=
  finite_law D span sep same clock

end
end Theory.FiniteData
