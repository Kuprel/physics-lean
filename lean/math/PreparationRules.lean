import Mathlib
import math.Irreducible

/-!
# The stage: mixtures and straight-line odds

A state is the list of odds for every question. Toss a coin between two
preparations and forget which one was made. The odds of that mixture are the
weighted odds. That mixing law is not derived here: it is the definition of
`forgotten`. The facts below unfold it, before any axiom.

* `forgotten_eq_combo`: the forgotten mixture is the weighted sum of the two
  states. This holds by the definition of `forgotten`.
* `convex_of_forgetting`: a set of states closed under that mixture is convex.
* `outcome_straight`: the odds of one question are a straight line in the state.
  This too unfolds the definition.
* `preparations_convex`: the lists of odds between 0 and 1 form such a set.
* `one_question_segment`, `coin_convex`: a coin asks one question, and its
  state space is the segment from 0 to 1. That the coin's states are all the
  odds from 0 to 1 is the definition of `preparations`, so these are checks of
  the definitions, not consequences of an axiom.

A reversible change, an invertible straight-line map of the state set onto
itself, is the subject of `Symmetries`.
-/

namespace Theory.PreparationRules

open Set

/-- A state assigns each question its odds of yes. -/
abbrev State (Q : Type*) := Q → ℝ

/-- Toss a coin of weight `t` between two preparations and forget the result.
The odds of each question are the weighted average. The weight `t` is the
chance that the first preparation was the one made. -/
def forgotten {Q : Type*} (t : ℝ) (a b : State Q) : State Q :=
  fun q => t * a q + (1 - t) * b q

/-- **The odds follow the mix.** The forgotten mixture is the weighted sum of
the two states in the space of lists. This is the definition of `forgotten`,
restated with the vector operations. -/
theorem forgotten_eq_combo {Q : Type*} (t : ℝ) (a b : State Q) :
    forgotten t a b = t • a + (1 - t) • b := by
  ext q
  simp [forgotten, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Convexity from the mixing law.** If the forgotten mixture of two states
is again a state, the set of states is convex. -/
theorem convex_of_forgetting {Q : Type*} {S : Set (State Q)}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      forgotten t a b ∈ S) :
    Convex ℝ S := by
  rw [convex_iff_add_mem]
  intro a ha b hb u v hu hv huv
  have hv' : v = 1 - u := by linarith
  rw [hv', ← forgotten_eq_combo]
  exact h a ha b hb u hu (by linarith)

/-- The odds of one question, read off the state. The map is affine: a
straight line, with no added constant. -/
def outcomeProb {Q : Type*} (q : Q) : State Q →ᵃ[ℝ] ℝ :=
  (LinearMap.proj q).toAffineMap

theorem outcomeProb_apply {Q : Type*} (q : Q) (s : State Q) :
    outcomeProb q s = s q := by
  simp [outcomeProb, LinearMap.proj_apply]

/-- **An outcome probability is a straight line.** On the forgotten mixture,
the odds of one question are the weighted odds. -/
theorem outcome_straight {Q : Type*} (q : Q) (t : ℝ) (a b : State Q) :
    outcomeProb q (forgotten t a b) =
      t * outcomeProb q a + (1 - t) * outcomeProb q b := by
  simp [outcomeProb_apply, forgotten]

/-- The states whose every odds lies between 0 and 1. -/
def preparations (Q : Type*) : Set (State Q) :=
  {s | ∀ q, s q ∈ Icc (0 : ℝ) 1}

/-- Forgetting the coin toss of two such states gives another. The odds stay
between 0 and 1. -/
theorem preparations_forget {Q : Type*} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {a b : State Q} (ha : a ∈ preparations Q) (hb : b ∈ preparations Q) :
    forgotten t a b ∈ preparations Q := by
  intro q
  simp only [preparations, Set.mem_ofPred, forgotten, mem_Icc] at ha hb ⊢
  have haq := ha q
  have hbq := hb q
  constructor <;> nlinarith

/-- **The states form a convex set.** Every list of odds between 0 and 1 is
allowed, and that set is closed under the forgotten mixture. -/
theorem preparations_convex (Q : Type*) : Convex ℝ (preparations Q) :=
  convex_of_forgetting fun _a ha _b hb _t ht0 ht1 =>
    preparations_forget ht0 ht1 ha hb

/-- A coin asks one question. Reading that question sends its states onto the
segment from 0 to 1. -/
theorem one_question_segment :
    outcomeProb () '' preparations Unit = Icc (0 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [outcomeProb_apply]
    simp only [preparations, Set.mem_ofPred] at hs
    exact hs ()
  · intro hp
    refine ⟨fun _ => p, ?_, ?_⟩
    · simp only [preparations, Set.mem_ofPred]
      intro _q
      exact hp
    · simp [outcomeProb_apply]

/-- **The coin is a segment.** Its state space is the segment from 0 to 1, which
is convex. The state space is all odds from 0 to 1 by the definition of
`preparations`; the content is that it is closed under mixing. -/
theorem coin_convex : Convex ℝ (Icc (0 : ℝ) 1) := by
  rw [← one_question_segment]
  exact (preparations_convex Unit).affine_image (outcomeProb ())

end Theory.PreparationRules
