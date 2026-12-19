import math.TestAvailability
import physics.OperationConditions

/-!
# Approximation, exactness, and grouping

With closed tests, uniform approximation gives all valid linear tests.
Without closure the five laws can be varied separately, even on a
single line segment with the same normalized readout.
-/
namespace Theory.Axioms
open Set ModelOperations OperationModels BitTestLimits
noncomputable section

/-- On a normalized readout, A7 and closure under uniform limits
supply A2, A3 and A8. Closure is an additional hypothesis. -/
theorem A7.consequences_of_closed_tests {V : Type*} [AddCommGroup V] [Module ℝ V]
    {O : Operations V} (approx : A7 O) (closed : ClosedTests O)
    {ι : Type*} [Fintype ι] {C : V →ₗ[ℝ] Matrix ι ι ℂ}
    (pos : ∀ x ∈ O.states, ∀ i, 0 ≤ (C x i i).re)
    (sum : ∀ x ∈ O.states, ∑ i, (C x i i).re = 1) :
    A2 O ∧ A3 O C ∧ A8 O := by
  have full : Full O := (exact_iff O approx).mp closed
  exact ⟨A2.of_full full,A3.of_full full pos sum,(complete_of_all_effects O full).2⟩

section Independence
open OmissionExamples TestAvailability

inductive TestLaw
  | mixtures | sequential | grouping | approximation | attainment

def TestLaw.holds (O : Operations Space) : TestLaw → Prop
  | .mixtures => A1 O
  | .sequential => A2 O
  | .grouping => A3 O coin
  | .approximation => A7 O
  | .attainment => A8 O

private theorem stationary_tests {O : Operations Space} (fixed : O.changes = ⊥) : A2 O := by
  intro f hf e he
  rw [fixed,Submonoid.mem_bot] at hf
  subst f
  exact he

private theorem constant_valid {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    MapsTo (⇑(a • total)) K (Icc 0 1) := by
  intro v hv
  simpa only [LinearMap.smul_apply,smul_eq_mul,weight hv,mul_one] using ha

private theorem grouping {O : Operations Space} (states : O.states ⊆ K)
    (constants : ∀ a ∈ Icc (0:ℝ) 1, a • total ∈ O.effects) : A3 O coin := by
  intro p hp
  let a := ∑ i, p i * (1/2)
  have ha : a ∈ Icc (0:ℝ) 1 := by
    rcases hp true with h|h <;> rcases hp false with k|k <;>
      norm_num [a,Fintype.sum_bool,h,k]
  refine ⟨_,constants a ha,fun v hv => ?_⟩
  simp [weight (states hv),fair (states hv),a]

private theorem no_mixtures : ¬ A1 (lab two true false) := by
  intro h
  have m := h (x := x) (y := y) (show x ∈ two by simp [two]) (show y ∈ two by simp [two])
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rcases (show _ ∈ two from m) with e|e <;>
    have eq := congrArg first (show (1/2:ℝ) • x + (1/2:ℝ) • y = _ from e) <;>
    norm_num [first,x,y] at eq

private theorem no_sequential : ¬ A2 asymmetric := by
  obtain ⟨f,hf,bad⟩ := missing_reflection
  exact fun h => bad (h exchange exchange_image f hf)

private theorem no_grouping : ¬ A3 (punctured K) coin := by
  intro h
  obtain ⟨f,hf,read⟩ := h (fun i => if i then 1 else 0) (by intro i; cases i <;> simp)
  obtain ⟨u,hu,miss⟩ := hf.2
  apply miss
  rw [read u hu]
  simp [fair hu]

private theorem constant_only : A8 (lab K false false) ∧ ¬ A7 (lab K false false) := by
  have flat : ∀ f ∈ (lab K false false).effects, ∀ u ∈ K, ∀ v ∈ K, f u = f v :=
    fun _ h => h.2.resolve_left (by decide)
  have attain : A8 (lab K false false) := by
    intro u hu v hv near
    obtain ⟨f,hf,lo,hi⟩ := near (1/2) (by norm_num)
    linarith [flat f hf u hu v hv]
  refine ⟨attain,fun approx => ?_⟩
  obtain ⟨f,hf,h0,h1⟩ := OperationalProperties.Approximation.distinguish approx attain
    first_valid right left rfl rfl
  exact zero_ne_one (h0.symm.trans ((flat f hf y right x left).trans h1))

private theorem no_attainment : ¬ A8 unsharp := by
  intro attain
  obtain ⟨g,hg,h0,h1⟩ := unsharp_dense.distinguish attain first_valid right left rfl rfl
  rcases hg.2 with below|sure
  · exact (below x left).ne h1
  · exact zero_ne_one (h0.symm.trans (sure y right))

/-- Hold fixed the two endpoint states and a fair binary readout. All
preparations lie on the segment between these endpoints. Each law fails
in an experiment satisfying the other four. -/
theorem independent_test_laws (omitLaw : TestLaw) :
    ∃ O : Operations Space, two ⊆ O.states ∧ O.states ⊆ K ∧
      ∀ law, TestLaw.holds O law ↔ law ≠ omitLaw := by
  have convex : Convex ℝ K := convex_segment x y
  have full := full_tests two false
  have ⟨approx,attain⟩ := complete_of_all_effects _ full
  have fullGroups : A3 (lab two true false) coin :=
    grouping includes fun _ ha => full _ fun _ h => constant_valid ha (includes h)
  have asymGroups : A3 asymmetric coin := by
    apply grouping (show asymmetric.states ⊆ K from Subset.rfl)
    intro a ha
    refine ⟨constant_valid ha,?_⟩
    rcases ha.2.lt_or_eq with h|rfl
    · exact .inl (by simpa [weight left] using h)
    · exact .inr (.inl (fun v hv => by simp [weight hv]))
  have flatGroups : A3 (lab K false false) coin :=
    grouping Subset.rfl fun _ ha => ⟨constant_valid ha,.inr fun u hu v hv => by
      simp [weight hu,weight hv]⟩
  have unsharpGroups : A3 unsharp coin := by
    apply grouping (show unsharp.states ⊆ K from Subset.rfl)
    intro a ha
    refine ⟨constant_valid ha,?_⟩
    rcases ha.2.lt_or_eq with h|rfl
    · exact .inl (fun v hv => by simpa [weight hv] using h)
    · exact .inr (fun v hv => by simp [weight hv])
  have ⟨dense,sharp⟩ := asymmetric_complete
  have ⟨dense',sharp'⟩ := punctured_complete K x left
  have ⟨flatAttain,flatBad⟩ := constant_only
  cases omitLaw
  case' mixtures => refine ⟨lab two true false,Subset.rfl,includes,?_⟩
  case' sequential => refine ⟨asymmetric,includes,Subset.rfl,?_⟩
  case' grouping => refine ⟨punctured K,includes,Subset.rfl,?_⟩
  case' approximation => refine ⟨lab K false false,includes,Subset.rfl,?_⟩
  case' attainment => refine ⟨unsharp,includes,Subset.rfl,?_⟩
  all_goals
    intro law
    cases law <;> simp [TestLaw.holds] <;>
      first | assumption | exact stationary_tests rfl | exact convex | exact no_mixtures |
        exact no_sequential | exact no_grouping | exact unsharp_dense | exact no_attainment
end Independence
end
end Theory.Axioms
