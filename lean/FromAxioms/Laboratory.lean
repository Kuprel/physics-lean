import FromAxioms.JointProducts
import FromAxioms.QuantumLinks

/-!
# Building the counted model from laboratory readings

Use the actual tests of the measured bit in both the subspace conditions and exact bit tests. The
product tables are obtained from the separate controls. An affine
test at weight one is extended by linearity to weighted preparations.
-/
namespace FromAxioms.Laboratory
open StateCount TestCones Postselection Apart PairTables BitCoords
open QubitFromModel Symmetries ManyTables
noncomputable section

variable {F : ℕ → StateCount.System}

abbrev Tomography (F : ℕ → StateCount.System) :=
  ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a*b))

/-- Independent controls, actual joint probabilities and the ability
to keep the runs with a recorded outcome, in either direction. -/
structure Labs (T : Tomography F) where
  tests : ∀ n, TestsFor (F n)
  odds : ∀ a b ha hb, Odds (T a b ha hb) (tests a).tests (tests b).tests
  left : ∀ a b ha hb, Retain (T a b ha hb) (tests a) (tests b)
  right : ∀ a b ha hb, Retain (JointProducts.swap (T a b ha hb)) (tests b) (tests a)
  separate : ∀ a b ha hb, ∃ I J : Type, Nonempty
    (SeparateLabs (T a b ha hb) (tests a).weight (tests b).weight (tests a).tests I J)

variable {T : Tomography F} (L : Labs T)

include L in
theorem independent (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ProductPreparations (T a b ha hb) := by
  obtain ⟨I,J,⟨d⟩⟩ := L.separate a b ha hb
  exact JointProducts.products _ _ _ (L.odds a b ha hb) (L.left a b ha hb)
    (L.right a b ha hb) d

def tables : Tables F :=
  fun a b ha hb => (T a b ha hb).withProducts (independent L a b ha hb)

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [Group H]
  {ρ : G →* (V →L[ℝ] V)} {S : Set V} (C : WeightedChart (F 2) S)

/-- exact bit tests, expressed on the same tests used to take the pair readings. -/
def ExactBitTests : Prop :=
  ∀ e : V →ᵃ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ e a ∧ e a ≤ 1) → homog C e ∈ (L.tests 2).tests

/-- the subspace conditions at one remaining level. -/
def Single : Prop :=
  ∀ e : V →ᵃ[ℝ] ℝ, homog C e ∈ (L.tests 2).tests → (∃ a ∈ S, e a = 0) →
    {a ∈ S | e a = 1}.Subsingleton

omit [FiniteDimensional ℝ V] in
theorem unique (h3 : Single L C) (h5 : ExactBitTests L C) : BitAxioms.SureYesIsUnique S := by
  intro g r hr hz x hx y hy h1 h2
  let e : V →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ V r
  exact h3 e (h5 e hr) hz ⟨hx,h1⟩ ⟨hy,h2⟩

omit [FiniteDimensional ℝ V] in
theorem positive (h5 : ExactBitTests L C) :
    LocalOddsNonneg C (tables L 2 2 (by decide) (by decide)) := by
  intro z hz e f he hf
  rw [pairOdds_apply,ProductLimits.read]
  exact L.odds 2 2 (by decide) (by decide) z hz _ (h5 _ he) _ (h5 _ hf)

abbrev pair := tables L 2 2 (by decide) (by decide)

/-- The model constructor has no product or conditional-cone hypothesis. -/
def counted (h1 : FiniteShape S) (mix : Convex ℝ S)
    (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
    (h4 : PurePaths ρ S) (h5 : ExactBitTests L C) (one : Single L C)
    (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
    (same : PairFaceIsBit C (pair L)) (action : PairAction C (pair L) H)
    (locality : LocalChanges C (pair L) h1.2 action ρ) : Model ρ S F H where
  cont := cont
  compact := h1.1
  convex := mix
  inside := h1.2
  stable := stable
  paths := h4
  unique := unique L C one h5
  tables := tables L
  faces := faces
  chart := C
  positive := positive L C h5
  shared := same
  action := action
  local_changes := locality

end
end FromAxioms.Laboratory
