import FromAxioms.StateFromTests
import FromAxioms.PhysicalSources
import FromAxioms.OmitOutcome
import FromAxioms.Readout
import FromAxioms.LocalExperiments
import FromAxioms.Spectator

/-! # The operational sources

Each node is a predicate on its own experiment. Read A4, A5 and A9 for
each applicable ordered pair of laboratories. A7 and A8 use one list of
reference-bit tests. A15 through A18 share a single embedding.
-/
namespace FromAxioms.SourceNode
open FromAxioms FromAxioms.ModelOperations FromAxioms.QuantumTheory
open Set Filter Topology
open scoped NNReal
noncomputable section

section Apparatus
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- A1. Closure of normalized preparations under an arbitrary probability mixture. -/
def A1 : Prop := Convex ℝ O.states

/-- Exact mixtures of binary tests, a target in the finite model. -/
def measurement_mixtures : Prop := Convex ℝ O.effects

/-- A2. Use a raw collection here. The project's Operations.changes already
packages this property into a submonoid. -/
def A2 (changes : Set (Module.End ℝ V)) : Prop :=
  ∀ f ∈ changes, ∀ g ∈ changes, f ∘ₗ g ∈ changes

/-- A3. Run an available test after an allowed change. -/
def A3 : Prop :=
  ∀ g ∈ O.changes, ∀ e ∈ O.effects, e ∘ₗ g ∈ O.effects

/-- A6. Every subset of the recorded outcomes is an available binary test.
Use the readout calibrated by the register's local outcomes. -/
def A6 {ι : Type*} [Fintype ι] (C : V →ₗ[ℝ] Matrix ι ι ℂ) : Prop :=
  Readout.Record O C

/-- The former A12. One test approximates the entire probability rule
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

/-- A12. Bit measurement completeness. Exactness concerns only the
two specified preparations. Other probabilities need not be attained. -/
def A12 : Prop := Approximation O ∧ Attainment O

variable {O}

theorem A12.approx (h : A12 O) : Approximation O := h.1

theorem A12.attain (h : A12 O) : Attainment O := h.2

/-- A valid rule reaching both endpoints gives an actual discriminator
on the same pair, without assuming closure of all available tests. -/
theorem A12.distinguish (h : A12 O) {e : Module.Dual ℝ V}
    (valid : MapsTo e O.states (Icc 0 1)) {x y : V}
    (hx : x ∈ O.states) (hy : y ∈ O.states) (ex : e x = 0) (ey : e y = 1) :
    ∃ g ∈ O.effects, g x = 0 ∧ g y = 1 := by
  apply h.attain x hx y hy
  intro ε hε
  obtain ⟨f,hf,close⟩ := h.approx e valid ε hε
  exact ⟨f,hf,by linarith [(abs_lt.mp (close x hx)).2],
    by linarith [(abs_lt.mp (close y hy)).1]⟩

end Apparatus

section Composite
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- Derived separation of preparations by their binary probabilities.
The canonical equivalence with the image is StateFromTests.representation. -/
def StateSeparation : Prop := Function.Injective E.read

/-- A4. Independent choice of the two marginals. -/
abbrev A4 : Prop := StateFromTests.A4 E

/-- A5. Retain either outcome of positive probability. Apply also to the
reversed lab order. The separation proof only needs conditioning the reference bit. -/
abbrev A5 : Prop := StateFromTests.A5 E

/-- A7. The bit comes with a finite, jointly determining list of binary tests. -/
abbrev A7 : Prop := StateFromTests.A7 E tests

/-- A8. Sequential closure of the bit state set in those coordinates.
The same closure condition can be imposed for other specified coordinates. -/
abbrev A8 : Prop := StateFromTests.A8 E tests

/-- A9. The marginal and joint frequencies determine the joint state. -/
abbrev A9 : Prop := StateFromTests.A9 E

theorem state_separation [Nonempty B] (h4 : A4 E) (h5 : A5 E)
    (h7 : A7 E tests) (h8 : A8 E tests) (h9 : A9 E) : StateSeparation E :=
  StateFromTests.separation E tests h4 h5 h7 h8 h9

end Composite

section Controls
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V))

/-- A10. Closure in the operator norm in centered coordinates. -/
def A10 : Prop := IsClosed (range ρ)

/-- The earlier, weaker condition. It requires motion only within
individual sectors and is retained for comparison examples. -/
def Sectorwise {I : Type*} (S : Set V) (sector : V → I) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, sector x = sector y →
    ∃ g : range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : range ρ) g ∧ g.val x = y

/-- A11. All pure states of the system have the same prescribed label.
Every pair is connected from the identity in the operator norm topology
of the actual control image. There is no restriction on mixed labels. -/
def A11 {I : Type*} (S : Set V) (sector : V → I) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, sector x = sector y ∧
    ∃ g : range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : range ρ) g ∧ g.val x = y

variable {ρ} {I : Type*} {S : Set V} {sector : V → I}

theorem A11.common (h : A11 ρ S sector) :
    ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, sector x = sector y :=
  fun x hx y hy => (h x hx y hy).1

theorem A11.reach (h : A11 ρ S sector) :
    ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ,
      ∃ g : range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : range ρ) g ∧ g.val x = y :=
  fun x hx y hy => (h x hx y hy).2

theorem A11.sectorwise (h : A11 ρ S sector) : Sectorwise ρ S sector :=
  fun x hx y hy _ => h.reach x hx y hy

end Controls

section Registers
open ManyTables
variable {F : ℕ → StateCount.System} (T : Tables F) (O : Family F)

/-- A13. Extend a reversible change by the identity on an unused bit. -/
def A13 : Prop :=
  ∀ n, 1 ≤ n → Spectator.Idle T n (O (size n)) (O (size (n+1)))

/-- A14. Couple the designated bit to each other site, with the remaining
sites acting as spectators on product preparations. -/
def A14 (b : Sites F) (D : PairFromModel.Changes) (J : PairWigner.Chart) : Prop :=
  ∀ n, 1 ≤ n → LocalExperiments.LocalUse T b n D J (O (size n))

end Registers

section Omission
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)

/-- A15. The smaller system parametrizes the zero-outcome face faithfully. -/
def A15 : Prop := InjOn j L.states ∧ ⇑j '' L.states = {x ∈ R.states | p x = 0}

/-- Extend tests to the larger system. -/
def test_extension : Prop :=
  ∀ g ∈ L.effects, ∃ f ∈ R.effects, ∀ x ∈ L.states, f (j x) = g x

/-- A16. Restrict tests to the smaller system. -/
def A16 : Prop :=
  ∀ f ∈ R.effects, ∃ g ∈ L.effects, ∀ x ∈ L.states, f (j x) = g x

/-- A17. Extend allowed transformations. -/
def A17 : Prop :=
  ∀ g ∈ L.changes, ∃ f ∈ R.changes, ∀ x ∈ L.states, f (j x) = j (g x)

/-- A18. Restrict transformations taking the face onto itself. -/
def A18 : Prop :=
  ∀ f ∈ R.changes, ⇑f '' (⇑j '' L.states) = ⇑j '' L.states →
    ∃ g ∈ L.changes, ∀ x ∈ L.states, f (j x) = j (g x)

/-- The same j must witness all five clauses for a fixed omitted outcome.
This equivalence assembles the full conclusion once test extension is proved. -/
theorem same_embedding :
    OmitOutcome.Subsystem L R p j ↔
    A15 L R p j ∧ test_extension L R j ∧ A16 L R j ∧ A17 L R j ∧ A18 L R j := by
  constructor
  · intro h
    exact ⟨⟨h.faithful,h.face⟩,h.extendTest,h.restrictTest,h.extend,h.restrict⟩
  · rintro ⟨⟨hi,hf⟩,he,hr,ht,hu⟩
    exact ⟨hi,hf,ht,hu,he,hr⟩

end Omission

end
end FromAxioms.SourceNode
