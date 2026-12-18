import math.BitTestLimits
import physics.OperationalConsequences

open Theory.OperationalProperties

namespace Theory.BitTestLimits
noncomputable section
open Set ModelOperations Axioms Filter Topology

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    (O : Operations W)

/-- An affine rule on the reduced coordinates is realized by a single
available test in the original laboratory, including its constant term. -/
theorem affine (a7 : A7 O) (closed : ClosedTests O) (C : W →ₗ[ℝ] ℝ × V)
    (S : Set V) (cal : C '' O.states = (fun v => ((1:ℝ),v)) '' S)
    (e : V →ᵃ[ℝ] ℝ) (valid : MapsTo e S (Icc 0 1)) :
    homogenize C e ∈ O.effects ∧ ∀ v ∈ S,
      ∃ x ∈ O.states, C x = (1,v) ∧ homogenize C e x = e v :=
  affine_of_approximation O a7 closed C S cal e valid

theorem completeness_iff : BitCompleteness O ↔ Approximation O ∧
    ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) →
      ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 0 → e y = 1 →
        ∃ g ∈ O.effects, g x = 0 ∧ g y = 1 :=
  ⟨fun h => ⟨h.1,(attainment_iff O h.1).mp h.2⟩,fun h => ⟨h.1,attainment O h.2⟩⟩

theorem of_all_effects (full : ∀ e : Module.Dual ℝ W,
    MapsTo e O.states (Icc 0 1) → e ∈ O.effects) : BitCompleteness O :=
  complete_of_all_effects O full

section Missing
variable (K : Set W) (x : W)

theorem still_dense (hx : x ∈ K) : BitCompleteness (punctured K) :=
  punctured_complete K x hx

theorem missing_half (hx : x ∈ K) (unit : Module.Dual ℝ W) (hu : ∀ y ∈ K, unit y = 1) :
    BitCompleteness (punctured K) ∧ ¬ ClosedTests (punctured K) :=
  ⟨still_dense K x hx,punctured_not_closed K x hx unit hu⟩
end Missing
end
end Theory.BitTestLimits
