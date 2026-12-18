import math.StateFromTests
import math.StaticExperiments
import math.OmitOutcome
import math.Readout
import math.LocalExperiments
import math.Spectator

/-!
# Properties of tests, states and controls

These predicates describe mathematical properties of a model. A theorem
that uses one must give its hypotheses explicitly or prove the property.
-/
namespace Theory.OperationalProperties
open Theory Theory.ModelOperations Theory.QuantumTheory
open Set Filter Topology
open scoped NNReal
noncomputable section

section Apparatus
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- Exact mixtures of binary tests, a target in the finite model. -/
def measurement_mixtures : Prop := Convex ℝ O.effects

/-- One test approximates the entire probability rule
on normalized preparations at each chosen accuracy. -/
def Approximation : Prop :=
  ∀ e : Module.Dual ℝ V, MapsTo e O.states (Icc 0 1) →
    ∀ ε : ℝ, 0 < ε → ∃ f ∈ O.effects, ∀ x ∈ O.states, |f x - e x| < ε

/-- A single available test must realize both endpoints for a fixed
pair that admits arbitrarily accurate discrimination. -/
def Attainment : Prop :=
  ∀ x ∈ O.states, ∀ y ∈ O.states,
    (∀ ε : ℝ, 0 < ε → ∃ f ∈ O.effects, f x < ε ∧ 1 - ε < f y) →
      ∃ g ∈ O.effects, g x = 0 ∧ g y = 1

/-- A valid rule reaching both endpoints gives an actual discriminator
on the same pair, without assuming closure of all available tests. -/
theorem Approximation.distinguish {O : Operations V} (approx : Approximation O)
    (attain : Attainment O) {e : Module.Dual ℝ V}
    (valid : MapsTo e O.states (Icc 0 1)) {x y : V}
    (hx : x ∈ O.states) (hy : y ∈ O.states) (ex : e x = 0) (ey : e y = 1) :
    ∃ g ∈ O.effects, g x = 0 ∧ g y = 1 := by
  apply attain x hx y hy
  intro ε hε
  obtain ⟨f,hf,close⟩ := approx e valid ε hε
  exact ⟨f,hf,by linarith [(abs_lt.mp (close x hx)).2],
    by linarith [(abs_lt.mp (close y hy)).1]⟩
end Apparatus

section Composite
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)

/-- Derived separation of preparations by their binary probabilities.
This condition says that the evaluation map is one-to-one. -/
def StateSeparation : Prop := Function.Injective E.read
end Composite

section Controls
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V))

/-- Continuous motion within each sector, with no condition between sectors. -/
def Sectorwise {I : Type*} (S : Set V) (sector : V → I) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, sector x = sector y →
    ∃ g : range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : range ρ) g ∧ g.val x = y
end Controls

section Omission
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W) (j : V →ₗ[ℝ] W)

/-- Extend tests to the larger system. -/
def test_extension : Prop :=
  ∀ g ∈ L.effects, ∃ f ∈ R.effects, ∀ x ∈ L.states, f (j x) = g x
end Omission
end
end Theory.OperationalProperties
