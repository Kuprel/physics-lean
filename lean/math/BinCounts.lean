import Mathlib
import math.Irreducible

/-!
# Constructing a measure from counts on bins

Only measurable sets are tested. Finite additivity over disjoint bins
already includes the empty selection. Exhaustion by initial segments then
gives countable additivity, with no assumption about finite total mass.
-/
namespace Theory.BinCounts
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

structure Refinement (N : Set X → ℝ≥0∞) : Prop where
  split : ∀ S : ℕ → Set X, (∀ i, MeasurableSet (S i)) →
    Pairwise (Function.onFun Disjoint S) → ∀ t : Finset ℕ,
      N (⋃ i ∈ t, S i) = ∑ i ∈ t, N (S i)
  exhaust : ∀ S : ℕ → Set X, (∀ i, MeasurableSet (S i)) →
    Pairwise (Function.onFun Disjoint S) →
    Tendsto (fun n => N (⋃ i ∈ Finset.range n, S i)) atTop (𝓝 (N (⋃ i, S i)))

variable {N : Set X → ℝ≥0∞} (h : Refinement N)
include h in
theorem blank : N ∅ = 0 := by
  simpa using h.split (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun _ _ _ => disjoint_bot_left) ∅

include h in
theorem countable (S : ℕ → Set X) (m : ∀ i, MeasurableSet (S i))
    (d : Pairwise (Function.onFun Disjoint S)) :
    N (⋃ i, S i) = ∑' i, N (S i) := by
  have lim := h.exhaust S m d
  simp_rw [h.split S m d] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_nat_tsum (fun i => N (S i)))

def measure (h : Refinement N) : Measure X :=
  Measure.ofMeasurable (fun s _ => N s) (blank h) (countable h)

theorem count {s : Set X} (hs : MeasurableSet s) : measure h s = N s :=
  Measure.ofMeasurable_apply _ hs

theorem of_measure {μ : Measure X} (matchN : ∀ s, MeasurableSet s → μ s = N s) :
    Refinement N := by
  have split : ∀ S : ℕ → Set X, (∀ i, MeasurableSet (S i)) →
      Pairwise (Function.onFun Disjoint S) → ∀ t : Finset ℕ,
        N (⋃ i ∈ t, S i) = ∑ i ∈ t, N (S i) := by
    intro S m d t
    have ms : MeasurableSet (⋃ i ∈ t, S i) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => m i
    rw [← matchN _ ms,
      measure_biUnion_finset (d.set_pairwise _) (fun i _ => m i)]
    exact Finset.sum_congr rfl fun i _ => matchN _ (m i)
  refine ⟨split,?_⟩
  intro S m d
  simp_rw [split S m d, ← matchN _ (MeasurableSet.iUnion m), measure_iUnion d m,
    show ∀ i, μ (S i) = N (S i) from fun i => matchN _ (m i)]
  exact ENNReal.tendsto_nat_tsum _

/-- Countable additivity on measured bins, without a normalization convention. -/
def Additive (N : Set X → ℝ≥0∞) : Prop :=
  ∀ S : ℕ → Set X, (∀ i, MeasurableSet (S i)) →
    Pairwise (Function.onFun Disjoint S) → N (⋃ i, S i) = ∑' i, N (S i)

/-- Finiteness at the empty set rules out the constant infinite counter.
No separate zero, finite splitting or exhaustion rules are needed. -/
theorem of_additive (finite : N ∅ < ∞) (add : Additive N) : Refinement N := by
  have zero : N ∅ = 0 := by
    by_contra ne
    have e := add (fun _ => ∅) (fun _ => MeasurableSet.empty)
      (fun _ _ _ => disjoint_bot_left)
    have top : N ∅ = ∞ := by simpa [ENNReal.tsum_const_eq_top_of_ne_zero ne] using e
    exact finite.ne top
  apply of_measure (μ := Measure.ofMeasurable (fun s _ => N s) zero add)
  exact fun _ hs => Measure.ofMeasurable_apply _ hs

theorem additive_iff (finite : N ∅ < ∞) : Additive N ↔ Refinement N :=
  ⟨of_additive finite,fun r => countable r⟩

/-- Values on nonmeasurable bins play no role in the equivalence. -/
theorem representation_iff : Refinement N ↔
    ∃! μ : Measure X, ∀ s, MeasurableSet s → μ s = N s := by
  constructor
  · intro c
    refine ⟨measure c,fun _ hs => count c hs,?_⟩
    intro μ e
    exact Measure.ext fun s hs => (e s hs).trans (count c hs).symm
  · rintro ⟨μ,k,_⟩
    exact of_measure k

end
end Theory.BinCounts
