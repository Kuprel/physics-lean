import math.FiniteClock
import physics.ClockConditions
import physics.FiniteLaboratories

namespace Theory
noncomputable section
open Set StateCount ModelOperations QuantumTheory PartOnePremises

open Clock

namespace FiniteData
open Axioms
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F) {N : ℕ}
  (a1 : WeightedPreparations O d) (a9 : WeightedTomography O d) (D : ℝ → (O N).changesˣ)

include a1 a9 in
/-- Clock independence of all probabilities is equality of changes
on the entire span, including on unnormalized preparations. -/
theorem clock_shift (a18 : A22 (readings D)) : TimeShift (interval D) := by
  intro a b h
  apply Units.ext
  apply Subtype.ext
  have base : (O N).states = Apart.base (weight O d a1 N) := (a1 N).2.1
  apply LinearMap.ext_on (show Submodule.span ℝ (O N).states = ⊤ by
    rw [base, WeightedReachability.base_spans])
  intro x hx
  have onCone (g : (O N).changesˣ) : operator (O N) g x ∈ (F N).cone := by
    have h := moves (O N) (allowed _ g) hx
    rw [base] at h
    exact h.1
  refine a9.1 N _ (onCone (interval D (a + h) (b + h))) _ (onCone (interval D a b)) ?_
  intro e he
  simpa only [readings, add_zero] using! a18 h 0 (a,b) (⟨x,hx⟩,⟨e,he⟩)

/-- One continuous probability law in elapsed time, derived without
a matrix representation or the full quantum reconstruction. -/
theorem finite_clock_law (a1 : WeightedPreparations O d) (a9 : WeightedTomography O d)
    (D : ℝ → (O N).changesˣ) (a18 : A22 (readings D))
    (a21 : A25.readings (O N) (fun t => operator (O N) (interval D 0 t))) :
    TimeShift (interval D) ∧ interval D 0 0 = 1 ∧
    (∀ s t, interval D 0 (s + t) = interval D 0 s * interval D 0 t) ∧
    ∀ x ∈ (O N).states, ∀ e ∈ (O N).effects,
      Continuous fun t => e (operator (O N) (interval D 0 t) x) := by
  have shift := clock_shift O d a1 a9 D a18
  have law := group_law_of_TimeShift _ (compose D) shift
  refine ⟨shift,by simp [interval],law,?_⟩
  have finite := A25.finite_of_readings (a1.spans N) (Apart.span_tests _ (a9.1 N)) a21
  exact ((Clock.FiniteReadings.stationary_iff _ law).mp finite).2.2
end FiniteData
end
end Theory
