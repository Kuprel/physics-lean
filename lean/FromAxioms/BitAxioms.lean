import Mathlib
import FromAxioms.BallFromSymmetry

/-!
# Step 2: the assumption in the axioms' own words

`BallFromSymmetry.lean` proves that the bit is a ball from one assumption that the page
only argues for in words: no measurement has two different best states. This file states
that assumption the way the axioms state it, and proves the two forms equal.

* **exact bit tests** says that every rule giving each state a probability between 0 and 1 in a
  straight-line way is a measurement. Such a rule is `s ↦ g s + b` with `g` linear.
* **the subspace conditions**, for the bit, says that the states on which a yes or no measurement surely says
  yes behave like a system with one level. A system with one level has one state.

Together: for every such rule that can say no for sure, at most one state says yes for
sure. That is `SureYesIsUnique`. The file proves that it gives "no measurement has two
best states", and the other way round, and then restates Step 2 with it.
-/

namespace FromAxioms.BitAxioms

open Metric Set

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **exact bit tests and the subspace conditions for the bit.** Take any rule `s ↦ g s + b` that gives every state a number
between 0 and 1 and gives some state 0. By exact bit tests it is a measurement. By the subspace conditions the states it
gives 1 form a system with one level, so there is at most one of them.

For a compact state set with an inside this is the same as "no measurement has two best
states" (`sureYesIsUnique_iff`), that is, the surface has no flat parts. It is one of three
separate forms of the subspace conditions in this library. `StateCount.ProperFace` is the subspace conditions for the count and
`TwoBits.SharedIsBit` is the subspace conditions for a pair. No theorem derives one form from another. -/
def SureYesIsUnique (S : Set V) : Prop :=
  ∀ (g : V →L[ℝ] ℝ) (b : ℝ), (∀ s ∈ S, 0 ≤ g s + b ∧ g s + b ≤ 1) → (∃ s ∈ S, g s + b = 0) →
    ∀ x ∈ S, ∀ y ∈ S, g x + b = 1 → g y + b = 1 → x = y

/-- A straight-line rule that takes one value on a set with an inside is zero. -/
theorem eq_zero_of_const_on_set_with_inside (f : V →L[ℝ] ℝ) (S : Set V)
    (hint : (interior S).Nonempty) (hconst : ∀ s ∈ S, ∀ t ∈ S, f s = f t) : f = 0 := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  ext v
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htpos : 0 < ε / (2 * ‖v‖) := by positivity
  have hhalf : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
  have hmem : c + (ε / (2 * ‖v‖)) • v ∈ ball c ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le,
      hhalf]
    linarith
  have h1 := hconst _ (interior_subset (hball hmem)) c (interior_subset hc)
  rw [map_add, map_smul, smul_eq_mul] at h1
  have h2 : ε / (2 * ‖v‖) * f v = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h htpos.ne'
  · simpa using h

/-- **From the axioms to the assumption of Step 2.** If the sure-yes state of every
measurement is unique, then no measurement has two different best states. The proof
rescales the rule `f` so that its values on the state space run from 0 to 1. -/
theorem no_two_best_states (S : Set V) (hcomp : IsCompact S) (hint : (interior S).Nonempty)
    (hA : SureYesIsUnique S) :
    ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y := by
  intro f hf x hx y hy hmx hmy
  obtain ⟨m0, hm0, hmin⟩ := hcomp.exists_isMinOn ⟨x, hx⟩ f.continuous.continuousOn
  have hmin' : ∀ z ∈ S, f m0 ≤ f z := fun z hz => isMinOn_iff.mp hmin z hz
  have hxy : f y = f x := le_antisymm (hmx y hy) (hmy x hx)
  have hd : 0 < f x - f m0 := by
    by_contra hcon
    have hle : f x ≤ f m0 := by linarith
    apply hf
    apply eq_zero_of_const_on_set_with_inside f S hint
    intro s hs t ht
    have h1 := hmin' s hs
    have h2 := hmx s hs
    have h3 := hmin' t ht
    have h4 := hmx t ht
    linarith
  have key : ∀ r : ℝ, 1 / (f x - f m0) * r + -(f m0) / (f x - f m0)
      = (r - f m0) / (f x - f m0) := by
    intro r
    ring
  refine hA ((1 / (f x - f m0)) • f) (-(f m0) / (f x - f m0)) ?_ ⟨m0, hm0, ?_⟩ x hx y hy ?_ ?_
  · intro s hs
    have h1 := hmin' s hs
    have h2 := hmx s hs
    rw [smul_apply, smul_eq_mul, key]
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  · rw [smul_apply, smul_eq_mul, key, sub_self, zero_div]
  · rw [smul_apply, smul_eq_mul, key, div_self hd.ne']
  · rw [smul_apply, smul_eq_mul, key, hxy, div_self hd.ne']

/-- **And back.** If no measurement has two different best states, then the sure-yes
state of every measurement is unique. So the two forms of the assumption say the same. -/
theorem sureYesIsUnique_of_no_two_best_states (S : Set V)
    (hface : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    SureYesIsUnique S := by
  intro g b hrange hzero x hx y hy h1x h1y
  obtain ⟨s0, _, h0⟩ := hzero
  have hg : g ≠ 0 := by
    rintro rfl
    simp only [zero_apply, zero_add] at h0 h1x
    linarith
  refine hface g hg x hx y hy (fun z hz => ?_) (fun z hz => ?_)
  · have := (hrange z hz).2
    linarith
  · have := (hrange z hz).2
    linarith

/-- The two forms of the assumption are equal for a compact state space with an inside. -/
theorem sureYesIsUnique_iff (S : Set V) (hcomp : IsCompact S) (hint : (interior S).Nonempty) :
    SureYesIsUnique S ↔
      ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
        (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y :=
  ⟨no_two_best_states S hcomp hint, sureYesIsUnique_of_no_two_best_states S⟩

end

/-- **Step 2 from the axioms as stated.** A compact group of symmetries acts on a compact
convex state space with an inside. The symmetries can turn any pure state into any other
(pure-state reachability). Every straight-line rule with values from 0 to 1 is a measurement, and the states
on which a measurement surely says yes form a system with one state (exact bit tests and the subspace conditions). Then the
state space is a round ball about a center that no symmetry moves. -/
theorem bit_is_a_ball_from_axioms {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hS : ∀ g, ρ g '' S ⊆ S)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hA : SureYesIsUnique S) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) (r : ℝ), 0 < r ∧
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g u v, B (ρ g u) (ρ g v) = B u v) ∧ (∀ g, ρ g c = c) ∧
      S = {s | B (s - c) (s - c) ≤ r ^ 2} :=
  FromAxioms.BallFromSymmetry.bit_is_a_ball_from_symmetry ρ hcont S hcomp hconv hint hS htrans
    (no_two_best_states S hcomp hint hA)

/-- **The assumption is not empty.** The segment from −1 to 1, the simplest ball, meets
it. So do all the hypotheses of the theorem above, by
`BallFromSymmetry.segment_satisfies_hypotheses`. -/
theorem segment_sure_yes_is_unique : SureYesIsUnique (closedBall (0 : ℝ) 1) :=
  sureYesIsUnique_of_no_two_best_states _
    FromAxioms.BallFromSymmetry.segment_satisfies_hypotheses.2.2.2.2.2.2

end FromAxioms.BitAxioms
