import Mathlib
import FromAxioms.SignalFrames

/-!
# Light cones, light rays and their shadows

This file is pure geometry of spacetime `E × ℝ`, where `E` is space (a real inner product
space) and the second coordinate is time, in units with the speed of light equal to 1.
It prepares a proof of Zeeman's theorem (E. C. Zeeman, Causality implies the Lorentz group,
J. Math. Phys. 5, 490 (1964), doi:10.1063/1.1704140); no step of that paper is assumed here.

The postulate S2 is read as Zeeman's order on events: `Before p q` says that `q` can be
reached from `p` by a signal slower than the top speed, which in coordinates means that `q`
lies strictly inside the future light cone of `p`. S2 alone (a finite top speed) gives only
that influence stays inside the closed cone; reading it as this order also assumes that every
speed below the top speed is possible in every direction, and that all frames agree on the
relation. Light signals give the light-like relation `LightBefore` instead. By Zeeman's
Lemma 1, a bijection that keeps either relation, with its inverse, keeps the other, so both
readings give the same maps; `lightBefore_iff_order` below is the step of that lemma that
recovers the light-like relation from the order. The results below describe, in terms of the
order alone, the objects that a change of frame keeping the order must also keep.

* `before_iff`, `unrelated_iff`, `lightBefore_iff_mink`: the order, the absence of any
  relation, and the light-like relation in terms of the Minkowski product `mink`.
* `null_orth_parallel`, `nonneg_of_orth_null`, `mink_null_ne_zero`: two light-like vectors
  with zero product are parallel, and a vector with zero product with a nonzero light-like
  vector is not time-like.
* `lightBefore_iff_order`: the light-like relation is defined by the order alone, as in
  Zeeman's Lemma 1.
* `cone_eq`, `cone_inter_cone`: a light ray is the intersection of two light cones.
* `shadow_line`: the events unrelated to every event of a light ray (its shadow) form the
  null hyperplane that contains the ray.
* `parallel_iff_shadow`: two light rays are parallel exactly when their shadows are equal or
  disjoint. This defines parallelism from the order without projective geometry, and differs
  from Zeeman's route through quadric surfaces.
* `null_avoiding_closure`: when space has at least two dimensions, every spacetime vector is
  a finite sum of light-like vectors that avoid any one given direction.
  `null_avoiding_fails_line` shows that this fails when space has one dimension.
* `null_closure_of_nontrivial`, `null_closure`: without the avoided direction, light-like
  vectors generate spacetime as soon as space is not a single point.
* Witnesses `lightBefore_witness` and `minkowski_witness`; the latter also gives two light-like
  vectors that are not parallel.
-/

namespace FromAxioms.Causality

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski product of two spacetime vectors (space, time): `⟪x, y⟫ - s t`. -/
def mink (v w : E × ℝ) : ℝ := ⟪v.1, w.1⟫_ℝ - v.2 * w.2
/-- S2 read as Zeeman's order: q can be reached from p by a signal slower than the top speed,
that is, q lies strictly inside the future light cone of p. Units with c = 1. -/
def Before (p q : E × ℝ) : Prop := ‖(q - p).1‖ < (q - p).2
/-- q lies on the future light cone of p and differs from p. -/
def LightBefore (p q : E × ℝ) : Prop := q ≠ p ∧ ‖(q - p).1‖ = (q - p).2
/-- The light cone of p, both halves, with p itself. -/
def cone (p : E × ℝ) : Set (E × ℝ) := {z | LightBefore p z ∨ z = p ∨ LightBefore z p}
/-- The line through p in direction k. -/
def line (p k : E × ℝ) : Set (E × ℝ) := {q | ∃ t : ℝ, q = p + t • k}
/-- Neither event can be reached from the other by a signal slower than the top speed. -/
def Unrelated (p q : E × ℝ) : Prop := ¬ Before p q ∧ ¬ Before q p
/-- The events unrelated to every event of S. -/
def shadow (S : Set (E × ℝ)) : Set (E × ℝ) := {z | ∀ p ∈ S, Unrelated p z}
/-- S1 and S2 read together for one change of frame. -/
def CausalAuto (f : E × ℝ ≃ E × ℝ) : Prop := ∀ p q, Before p q ↔ Before (f p) (f q)
/-- Time the new frame assigns to one tick of a clock at rest at the old origin. -/
def rate (f : E × ℝ → E × ℝ) : ℝ := (f (0, 1) - f 0).2
/-- Clock-rate reciprocity, S1 read for clocks: a clock at rest in either frame is found by
the other frame to tick at the same rate. It fixes the dilation that Zeeman's theorem leaves
open. It differs from the velocity reciprocity of Berzi and Gorini (1969),
doi:10.1063/1.1665000, which they derive rather than assume. -/
def ClockReciprocity (f : E × ℝ ≃ E × ℝ) : Prop := rate f = rate f.symm

/-! ## The Minkowski product -/

section Algebra

variable (u v w : E × ℝ) (c : ℝ)

/-- The Minkowski product is symmetric. -/
theorem mink_symm : mink v w = mink w v := by
  simp only [mink, real_inner_comm, mul_comm]

/-- The Minkowski square is the squared length in space minus the squared time. -/
theorem mink_self : mink v v = ‖v.1‖ ^ 2 - v.2 ^ 2 := by
  rw [mink, real_inner_self_eq_norm_sq]; ring

/-- The product is additive in the first slot. -/
theorem mink_add_left : mink (u + v) w = mink u w + mink v w := by
  simp only [mink, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

/-- The product is additive in the second slot. -/
theorem mink_add_right : mink u (v + w) = mink u v + mink u w := by
  simp only [mink, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

/-- The product respects subtraction in the first slot. -/
theorem mink_sub_left : mink (u - v) w = mink u w - mink v w := by
  simp only [mink, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

/-- The product respects subtraction in the second slot. -/
theorem mink_sub_right : mink u (v - w) = mink u v - mink u w := by
  simp only [mink, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

/-- The product respects negation in the first slot. -/
theorem mink_neg_left : mink (-v) w = -mink v w := by
  simp only [mink, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring

/-- The product respects negation in the second slot. -/
theorem mink_neg_right : mink v (-w) = -mink v w := by
  simp only [mink, Prod.fst_neg, Prod.snd_neg, inner_neg_right]; ring

/-- The product respects scaling in the first slot. -/
theorem mink_smul_left : mink (c • v) w = c * mink v w := by
  simp only [mink, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring

/-- The product respects scaling in the second slot. -/
theorem mink_smul_right : mink v (c • w) = c * mink v w := by
  simp only [mink, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring

/-- The Minkowski square of a difference. -/
theorem mink_sub_sub : mink (u - v) (u - v) = mink u u - 2 * mink u v + mink v v := by
  simp only [mink_sub_left, mink_sub_right, mink_symm v u]; ring

/-- The Minkowski square of `u - c v`. -/
theorem mink_sub_smul :
    mink (u - c • v) (u - c • v) = mink u u - 2 * c * mink u v + c ^ 2 * mink v v := by
  simp only [mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, mink_symm v u]
  ring

end Algebra

/-- A vector with no time part and zero Minkowski square is zero. -/
theorem eq_zero_of_mink {w : E × ℝ} (hw : mink w w = 0) (h2 : w.2 = 0) : w = 0 := by
  rw [mink_self, h2] at hw
  have h1 : w.1 = 0 := by
    have : ‖w.1‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  exact Prod.ext h1 h2

/-- A nonzero light-like vector has a nonzero time part. -/
theorem snd_ne_zero_of_null {k : E × ℝ} (hk : mink k k = 0) (hk0 : k ≠ 0) : k.2 ≠ 0 :=
  fun h => hk0 (eq_zero_of_mink hk h)

/-- A vector is strictly inside the future cone exactly when its Minkowski square is
negative and its time part is positive. -/
theorem lt_iff_mink (v : E × ℝ) : ‖v.1‖ < v.2 ↔ mink v v < 0 ∧ 0 < v.2 := by
  rw [mink_self]
  have h0 := norm_nonneg v.1
  constructor
  · intro h
    exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    by_contra h
    push Not at h
    nlinarith

/-- The order of S2 in terms of the Minkowski product. -/
theorem before_iff (p q : E × ℝ) :
    Before p q ↔ mink (q - p) (q - p) < 0 ∧ 0 < (q - p).2 :=
  lt_iff_mink (q - p)

/-- Two events are unrelated exactly when their separation is not time-like. -/
theorem unrelated_iff (p z : E × ℝ) : Unrelated p z ↔ 0 ≤ mink (z - p) (z - p) := by
  have hpz : p - z = -(z - p) := (neg_sub z p).symm
  rw [Unrelated, before_iff, before_iff, hpz, mink_neg_left, mink_neg_right, neg_neg,
    Prod.snd_neg]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hm
    push Not at hm
    rcases lt_trichotomy (z - p).2 0 with hs | hs | hs
    · exact h2 ⟨hm, by linarith⟩
    · rw [mink_self, hs] at hm
      nlinarith [sq_nonneg ‖(z - p).1‖]
    · exact h1 ⟨hm, hs⟩
  · intro hm
    exact ⟨fun h => absurd h.1 (not_lt.mpr hm), fun h => absurd h.1 (not_lt.mpr hm)⟩

/-- A vector is light-like exactly when its space length equals its time part up to sign. -/
theorem null_iff (v : E × ℝ) : mink v v = 0 ↔ ‖v.1‖ = v.2 ∨ ‖v.1‖ = -v.2 := by
  rw [mink_self, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- The light-like relation in terms of the Minkowski product. -/
theorem lightBefore_iff_mink (p q : E × ℝ) :
    LightBefore p q ↔ mink (q - p) (q - p) = 0 ∧ 0 < (q - p).2 := by
  rw [LightBefore, null_iff]
  have h0 := norm_nonneg (q - p).1
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨Or.inl h, lt_of_le_of_ne (h ▸ h0) fun hs => hne ?_⟩
    have h1 : (q - p).1 = 0 := norm_eq_zero.mp (h.trans hs.symm)
    exact sub_eq_zero.mp (Prod.ext h1 hs.symm)
  · rintro ⟨h | h, hs⟩
    · refine ⟨fun hqp => ?_, h⟩
      rw [hqp, sub_self] at hs
      exact lt_irrefl _ hs
    · linarith

/-! ## Light-like vectors -/

/-- Two light-like vectors with zero Minkowski product are parallel. The proof combines them
so that the time part cancels; the result has zero square, so it is zero. -/
theorem null_orth_parallel {u v : E × ℝ} (hu : mink u u = 0) (hv : mink v v = 0)
    (h : mink u v = 0) (hu0 : u ≠ 0) : ∃ c : ℝ, v = c • u := by
  have hs := snd_ne_zero_of_null hu hu0
  have h' : mink v u = 0 := by rw [mink_symm]; exact h
  set w := u.2 • v - v.2 • u with hw
  have hw2 : w.2 = 0 := by
    simp only [hw, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
  have hww : mink w w = 0 := by
    simp only [hw, mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, hu, hv, h,
      h']
    ring
  have h0 := eq_zero_of_mink hww hw2
  refine ⟨v.2 / u.2, ?_⟩
  rw [hw, sub_eq_zero] at h0
  rw [div_eq_inv_mul, mul_smul, ← h0, inv_smul_smul₀ hs]

/-- A vector whose Minkowski product with a nonzero light-like vector is zero is not
time-like. -/
theorem nonneg_of_orth_null {k w : E × ℝ} (hk : mink k k = 0) (hk0 : k ≠ 0)
    (h : mink w k = 0) : 0 ≤ mink w w := by
  have hs := snd_ne_zero_of_null hk hk0
  have h' : mink k w = 0 := by rw [mink_symm]; exact h
  set w' := w - (w.2 / k.2) • k with hw
  have hw2 : w'.2 = 0 := by
    simp only [hw, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; field_simp; ring
  have hww : mink w' w' = mink w w := by
    simp only [hw, mink_sub_left, mink_sub_right, mink_smul_left, mink_smul_right, hk, h, h']
    ring
  rw [← hww, mink_self, hw2]
  nlinarith [sq_nonneg ‖w'.1‖]

/-- Two light-like vectors that are not parallel have nonzero Minkowski product. -/
theorem mink_null_ne_zero {k k' : E × ℝ} (hk : mink k k = 0) (hk' : mink k' k' = 0)
    (hk0 : k ≠ 0) (hn : ¬ ∃ c : ℝ, k' = c • k) : mink k k' ≠ 0 :=
  fun h => hn (null_orth_parallel hk hk' h hk0)

/-! ## The light-like relation from the order -/

omit [InnerProductSpace ℝ E] in
/-- **The light-like relation is defined by the order.** The event `q` lies on the future
light cone of `p` exactly when it differs from `p`, cannot be influenced by `p`, and yet every
event after `q` in the order is also after `p`. This is the step in the proof of Zeeman's
Lemma 1 (1964) that recovers light-like separation from the order. -/
theorem lightBefore_iff_order (p q : E × ℝ) :
    LightBefore p q ↔ q ≠ p ∧ ¬ Before p q ∧ ∀ z, Before q z → Before p z := by
  constructor
  · rintro ⟨hne, heq⟩
    refine ⟨hne, fun h => ?_, fun z hz => ?_⟩
    · rw [Before, heq] at h
      exact lt_irrefl _ h
    · have hzp : z - p = (z - q) + (q - p) := by abel
      rw [Before] at hz ⊢
      rw [hzp, Prod.fst_add, Prod.snd_add]
      linarith [norm_add_le (z - q).1 (q - p).1]
  · rintro ⟨hne, hnb, hall⟩
    refine ⟨hne, le_antisymm ?_ (not_lt.mp hnb)⟩
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hz : Before q (q + ((0 : E), ε)) := by
      simp only [Before, add_sub_cancel_left, norm_zero]
      exact hε
    have h := hall _ hz
    simp only [Before, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      add_zero] at h ⊢
    linarith

/-- The light cone of `p` is the set of events at light-like or zero separation from `p`. -/
theorem cone_eq (p : E × ℝ) : cone p = {z | mink (z - p) (z - p) = 0} := by
  ext z
  have hpz : p - z = -(z - p) := (neg_sub z p).symm
  simp only [cone, LightBefore, Set.mem_ofPred_eq, hpz, Prod.fst_neg, Prod.snd_neg, norm_neg,
    null_iff]
  constructor
  · rintro (⟨_, h⟩ | rfl | ⟨_, h⟩)
    · exact Or.inl h
    · simp
    · exact Or.inr h
  · intro h
    by_cases hz : z = p
    · exact Or.inr (Or.inl hz)
    · rcases h with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr (Or.inr ⟨Ne.symm hz, h⟩)

/-- **A light ray is the intersection of two light cones** (Zeeman 1964): when `q` is on the
future light cone of `p`, the events on both cones are exactly those on the line through
`p` and `q`. -/
theorem cone_inter_cone {p q : E × ℝ} (h : LightBefore p q) :
    cone p ∩ cone q = line p (q - p) := by
  have hk : mink (q - p) (q - p) = 0 := ((lightBefore_iff_mink p q).mp h).1
  have hk0 : q - p ≠ 0 := sub_ne_zero.mpr h.1
  ext z
  rw [Set.mem_inter_iff, cone_eq, cone_eq]
  simp only [line, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hzq : z - q = (z - p) - (q - p) := by abel
    rw [hzq, mink_sub_sub, h1, hk] at h2
    have hkw : mink (q - p) (z - p) = 0 := by rw [mink_symm]; linarith
    obtain ⟨c, hc⟩ := null_orth_parallel hk h1 hkw hk0
    exact ⟨c, sub_eq_iff_eq_add'.mp hc⟩
  · rintro ⟨t, rfl⟩
    have e : p + t • (q - p) - q = (t - 1) • (q - p) := by rw [sub_smul, one_smul]; abel
    rw [add_sub_cancel_left, e, mink_smul_left, mink_smul_right, mink_smul_left,
      mink_smul_right, hk]
    simp

/-! ## Shadows of light rays -/

/-- **The shadow of a light ray is its null hyperplane.** The events unrelated to every event
of the line through `p` in a nonzero light-like direction `k` are those whose separation from
`p` has zero Minkowski product with `k`. -/
theorem shadow_line {k : E × ℝ} (p : E × ℝ) (hk : mink k k = 0) (hk0 : k ≠ 0) :
    shadow (line p k) = {z | mink (z - p) k = 0} := by
  have key : ∀ (z : E × ℝ) (t : ℝ), mink (z - (p + t • k)) (z - (p + t • k)) =
      mink (z - p) (z - p) - 2 * t * mink (z - p) k := by
    intro z t
    rw [show z - (p + t • k) = (z - p) - t • k by abel, mink_sub_smul, hk]
    ring
  ext z
  simp only [shadow, line, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hm
    set t := (mink (z - p) (z - p) + 1) / (2 * mink (z - p) k)
    have hu := (unrelated_iff _ _).mp (h (p + t • k) ⟨t, rfl⟩)
    rw [key] at hu
    have : 2 * t * mink (z - p) k = mink (z - p) (z - p) + 1 := by
      simp only [t]; field_simp
    linarith
  · rintro hm x ⟨t, rfl⟩
    rw [unrelated_iff, key, hm, mul_zero, sub_zero]
    exact nonneg_of_orth_null hk hk0 hm

/-- **Parallel light rays from the order.** Two light rays are parallel exactly when their
shadows are equal or disjoint. Since shadows are defined from the order, so is parallelism.
Zeeman (1964) proved that parallel rays stay parallel through the projective geometry of
quadric surfaces; this characterization replaces that step. -/
theorem parallel_iff_shadow {k k' : E × ℝ} (p q : E × ℝ) (hk : mink k k = 0) (hk0 : k ≠ 0)
    (hk' : mink k' k' = 0) (hk0' : k' ≠ 0) :
    (∃ c : ℝ, k' = c • k) ↔ (shadow (line p k) = shadow (line q k') ∨
      Disjoint (shadow (line p k)) (shadow (line q k'))) := by
  rw [shadow_line p hk hk0, shadow_line q hk' hk0']
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; exact hk0' (zero_smul ℝ k)
    have hsplit : ∀ z : E × ℝ, mink (z - q) (c • k) =
        c * (mink (z - p) k - mink (q - p) k) := by
      intro z
      rw [mink_smul_right, show z - q = (z - p) - (q - p) by abel, mink_sub_left]
    by_cases h0 : mink (q - p) k = 0
    · left
      ext z
      simp only [Set.mem_ofPred_eq, hsplit, h0, sub_zero, mul_eq_zero, hc, false_or]
    · right
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have h1 : mink (z - p) k = 0 := hz1
      have h3 : mink (z - q) (c • k) = 0 := hz2
      rw [hsplit, h1, zero_sub] at h3
      rcases mul_eq_zero.mp h3 with h | h
      · exact hc h
      · exact h0 (neg_eq_zero.mp h)
  · intro h
    by_contra hn
    have hm := mink_null_ne_zero hk hk' hk0 hn
    have e1 : ∀ β : ℝ, mink (p + β • k - p) k = 0 := by
      intro β; rw [add_sub_cancel_left, mink_smul_left, hk, mul_zero]
    have e2 : ∀ β : ℝ, mink (p + β • k - q) k' = β * mink k k' - mink (q - p) k' := by
      intro β
      rw [show p + β • k - q = β • k - (q - p) by abel, mink_sub_left, mink_smul_left]
    set α := mink (q - p) k' / mink k k'
    have hα : α * mink k k' = mink (q - p) k' := by simp only [α]; field_simp
    rcases h with h | h
    · have h1 : p + (α + 1) • k ∈ {z | mink (z - p) k = 0} := e1 _
      rw [h] at h1
      have h2 := e2 (α + 1)
      rw [h1, add_mul, hα] at h2
      exact hm (by linarith)
    · exact Set.disjoint_left.mp h (e1 α) (show _ = (0 : ℝ) by rw [e2, hα, sub_self])

/-! ## Light-like vectors span spacetime when space has two or more dimensions -/

/-- **Light-like vectors avoiding one direction generate spacetime.** When space has at least
two dimensions, every spacetime vector is a finite sum of nonzero light-like vectors none of
which is a multiple of a given vector `k`. Proof: some `e` in space is not a multiple of the
space part of `k`; then `(e, ‖e‖)` and `(-e, ‖e‖)` qualify and give the time direction, and
every `(a, ‖a‖)` with `a` not a multiple of `k.1` qualifies, which with `a = b + e` and
`a = e` covers the multiples `b` of `k.1` too. -/
theorem null_avoiding_closure {k : E × ℝ} (hE : 2 ≤ finrank ℝ E) (v : E × ℝ) :
    v ∈ AddSubmonoid.closure {u : E × ℝ | mink u u = 0 ∧ u ≠ 0 ∧ ¬ ∃ c : ℝ, u = c • k} := by
  set S := {u : E × ℝ | mink u u = 0 ∧ u ≠ 0 ∧ ¬ ∃ c : ℝ, u = c • k} with hSdef
  have hS : ∀ a : E, (∀ c : ℝ, a ≠ c • k.1) → ((a, ‖a‖) : E × ℝ) ∈ S := by
    intro a ha
    refine ⟨?_, fun h => ha 0 ?_, fun ⟨c, hc⟩ => ha c (congrArg Prod.fst hc)⟩
    · simp only [mink, real_inner_self_eq_norm_mul_norm, sub_self]
    · rw [zero_smul]; exact congrArg Prod.fst h
  obtain ⟨e, he⟩ : ∃ e : E, ∀ c : ℝ, e ≠ c • k.1 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℝ) k.1 (fun w => let ⟨c, hc⟩ := h w; ⟨c, hc.symm⟩)
    omega
  have he' : ∀ c : ℝ, -e ≠ c • k.1 := by
    intro c h; apply he (-c); rw [neg_smul, ← h, neg_neg]
  have hne : ‖e‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h0; apply he 0; rw [h0, zero_smul]
  set T := Submodule.span ℝ S
  have time : ((0 : E), (1 : ℝ)) ∈ T := by
    have h2 : ((0 : E), 2 * ‖e‖) ∈ T := by
      have : ((0 : E), 2 * ‖e‖) = (e, ‖e‖) + (-e, ‖-e‖) := by
        ext <;> simp [two_mul]
      rw [this]
      exact T.add_mem (Submodule.subset_span (hS e he))
        (Submodule.subset_span (hS (-e) he'))
    have : ((0 : E), (1 : ℝ)) = (2 * ‖e‖)⁻¹ • ((0 : E), 2 * ‖e‖) := by
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]; field_simp
    rw [this]
    exact T.smul_mem _ h2
  have base : ∀ a : E, (∀ c : ℝ, a ≠ c • k.1) → ((a, (0 : ℝ)) : E × ℝ) ∈ T := by
    intro a ha
    have : ((a, (0 : ℝ)) : E × ℝ) = (a, ‖a‖) - ‖a‖ • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [this]
    exact T.sub_mem (Submodule.subset_span (hS a ha)) (T.smul_mem _ time)
  have space : ∀ a : E, ((a, (0 : ℝ)) : E × ℝ) ∈ T := by
    intro a
    by_cases ha : ∀ c : ℝ, a ≠ c • k.1
    · exact base a ha
    · push Not at ha
      obtain ⟨c, rfl⟩ := ha
      have h1 : ∀ d : ℝ, c • k.1 + e ≠ d • k.1 := by
        intro d h; apply he (d - c); rw [sub_smul, ← h]; abel
      have : ((c • k.1, (0 : ℝ)) : E × ℝ) = (c • k.1 + e, 0) - (e, 0) := by
        ext <;> simp
      rw [this]
      exact T.sub_mem (base _ h1) (base e he)
  have hv : v ∈ T := by
    have : v = (v.1, 0) + v.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [this]
    exact T.add_mem (space v.1) (T.smul_mem _ time)
  have hv' : v ∈ T.toAddSubmonoid := hv
  rw [Submodule.span_eq_closure] at hv'
  refine AddSubmonoid.closure_le.mpr (fun x hx => ?_) hv'
  obtain ⟨c, -, u, hu, rfl⟩ := Set.mem_smul.mp hx
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · refine AddSubmonoid.subset_closure ⟨?_, smul_ne_zero hc hu.2.1, fun ⟨d, hd⟩ => ?_⟩
    · rw [mink_smul_left, mink_smul_right, hu.1, mul_zero, mul_zero]
    · exact hu.2.2 ⟨c⁻¹ * d, by rw [mul_smul, ← hd, inv_smul_smul₀ hc]⟩

/-- When space is not a single point, every spacetime vector is a finite sum of light-like
vectors. Unlike `null_avoiding_closure`, this holds also when space has one dimension: there
`(1, 1)` and `(-1, 1)` and their multiples suffice. Proof: for a nonzero `e`, the light-like
vectors `(e, ‖e‖)` and `(-e, ‖e‖)` give the time direction, and every `(a, ‖a‖)` is light-like,
so subtracting time gives every space direction. -/
theorem null_closure_of_nontrivial [Nontrivial E] (v : E × ℝ) :
    v ∈ AddSubmonoid.closure {u : E × ℝ | mink u u = 0} := by
  set S := {u : E × ℝ | mink u u = 0} with hSdef
  have hS : ∀ a : E, ((a, ‖a‖) : E × ℝ) ∈ S := by
    intro a
    simp only [hSdef, Set.mem_ofPred_eq, mink, real_inner_self_eq_norm_mul_norm, sub_self]
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  set T := Submodule.span ℝ S
  have time : ((0 : E), (1 : ℝ)) ∈ T := by
    have h2 : ((0 : E), 2 * ‖e‖) ∈ T := by
      have : ((0 : E), 2 * ‖e‖) = (e, ‖e‖) + (-e, ‖-e‖) := by
        ext <;> simp [two_mul]
      rw [this]
      exact T.add_mem (Submodule.subset_span (hS e)) (Submodule.subset_span (hS (-e)))
    have : ((0 : E), (1 : ℝ)) = (2 * ‖e‖)⁻¹ • ((0 : E), 2 * ‖e‖) := by
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]; field_simp
    rw [this]
    exact T.smul_mem _ h2
  have hv : v ∈ T := by
    have : v = (v.1, ‖v.1‖) - (‖v.1‖ - v.2) • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [this]
    exact T.sub_mem (Submodule.subset_span (hS v.1)) (T.smul_mem _ time)
  have hv' : v ∈ T.toAddSubmonoid := hv
  rw [Submodule.span_eq_closure] at hv'
  refine AddSubmonoid.closure_le.mpr (fun x hx => ?_) hv'
  obtain ⟨c, -, u, hu, rfl⟩ := Set.mem_smul.mp hx
  refine AddSubmonoid.subset_closure ?_
  show mink (c • u) (c • u) = 0
  rw [mink_smul_left, mink_smul_right, hu, mul_zero, mul_zero]

/-- When space has at least two dimensions, every spacetime vector is a finite sum of
light-like vectors. This is `null_closure_of_nontrivial` in the form the next files use; the
bound 2 is stronger than needed, since one space dimension already suffices. -/
theorem null_closure (hE : 2 ≤ finrank ℝ E) (v : E × ℝ) :
    v ∈ AddSubmonoid.closure {u : E × ℝ | mink u u = 0} :=
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  null_closure_of_nontrivial v

/-- **Counterexample: one space dimension.** With space `ℝ` (so `finrank ℝ ℝ = 1`) and
`k = (1, 1)`, every nonzero light-like vector not parallel to `k` is a multiple of `(-1, 1)`,
so every finite sum of them has coordinates adding to zero, and `(1, 1)` is not such a sum.
So the dimension hypothesis of `null_avoiding_closure` cannot be dropped. -/
theorem null_avoiding_fails_line :
    (∀ w ∈ AddSubmonoid.closure {u : ℝ × ℝ | mink u u = 0 ∧ u ≠ 0 ∧
        ¬ ∃ c : ℝ, u = c • ((1 : ℝ), (1 : ℝ))}, w.1 + w.2 = 0) ∧
    ((1 : ℝ), (1 : ℝ)) ∉ AddSubmonoid.closure {u : ℝ × ℝ | mink u u = 0 ∧ u ≠ 0 ∧
        ¬ ∃ c : ℝ, u = c • ((1 : ℝ), (1 : ℝ))} := by
  have key : ∀ w ∈ AddSubmonoid.closure {u : ℝ × ℝ | mink u u = 0 ∧ u ≠ 0 ∧
      ¬ ∃ c : ℝ, u = c • ((1 : ℝ), (1 : ℝ))}, w.1 + w.2 = 0 := by
    intro w hw
    induction hw using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨hnull, -, hnot⟩ := hu
      rw [null_iff, Real.norm_eq_abs] at hnull
      have h2 : u.1 = u.2 ∨ u.1 = -u.2 := by
        rcases abs_choice u.1 with h | h <;> rcases hnull with h' | h' <;>
          [left; right; right; left] <;> linarith
      rcases h2 with h | h
      · exact absurd ⟨u.2, by ext <;> simp [h]⟩ hnot
      · linarith
    | zero => simp
    | add x y _ _ hx hy => simp only [Prod.fst_add, Prod.snd_add]; linarith
  refine ⟨key, fun h => ?_⟩
  have := key _ h
  norm_num at this

/-! ## Witnesses -/

/-- **Witness.** For a unit vector `e` in space, `(e, 1)` is light-like, and it lies on the
future light cone of the origin. -/
theorem lightBefore_witness {e : E} (he : ‖e‖ = 1) :
    mink (e, (1 : ℝ)) (e, 1) = 0 ∧ LightBefore 0 (e, (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mink_self, he]; norm_num
  · intro h; have := congrArg Prod.snd h; simp at this
  · simp [he]

/-- **Witness in Minkowski space.** For three-dimensional Euclidean space (3+1 Minkowski
space), the dimension hypothesis holds, and with `e` the first unit vector the vectors
`k = (e, 1)` and `k' = (-e, 1)` are nonzero, light-like and on the future cone of the origin,
`k'` is not a multiple of `k`, and their Minkowski product is `-2`. So the hypotheses of
every result above can hold, including the non-parallel case of `mink_null_ne_zero` and
`parallel_iff_shadow`. -/
theorem minkowski_witness :
    2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    ∃ k k' : EuclideanSpace ℝ (Fin 3) × ℝ, mink k k = 0 ∧ k ≠ 0 ∧ LightBefore 0 k ∧
      mink k' k' = 0 ∧ k' ≠ 0 ∧ LightBefore 0 k' ∧ (¬ ∃ c : ℝ, k' = c • k) ∧
      mink k k' = -2 := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, EuclideanSpace.single, PiLp.norm_single]; simp
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  obtain ⟨h1, h2⟩ := lightBefore_witness he
  obtain ⟨h1', h2'⟩ := lightBefore_witness he'
  refine ⟨by simp, (e, 1), (-e, 1), h1, fun h => by simpa using congrArg Prod.snd h, h2, h1',
    fun h => by simpa using congrArg Prod.snd h, h2', ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have ht : (1 : ℝ) = c * 1 := by simpa using congrArg Prod.snd hc
    have hs : -e = c • e := congrArg Prod.fst hc
    rw [mul_one] at ht
    rw [← ht, one_smul] at hs
    exact he0 (by
      have : (2 : ℝ) • e = 0 := by rw [two_smul]; nth_rewrite 1 [← hs]; exact neg_add_cancel e
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero)
  · simp only [mink, inner_neg_right, hee]; norm_num

end FromAxioms.Causality

/-!
# A causal automorphism is affine

This part proves that a change of frame which keeps the order of S2 both ways (a
`CausalAuto`) is an affine map, when space has at least two dimensions. It is the first half of
Zeeman's theorem (E. C. Zeeman, Causality implies the Lorentz group, J. Math. Phys. 5, 490
(1964), doi:10.1063/1.1704140). No linearity, continuity, homogeneity or isotropy is assumed.

The proof follows Zeeman's Lemmas 1 and 2 and differs from his Lemma 3 on.

* `lightBefore_map`: the light-like relation is kept, since it is defined by the order
  (`lightBefore_iff_order`), as in Zeeman's Lemma 1.
* `image_cone`, `image_line`: light cones go to light cones, and so light rays, which are
  intersections of two cones (`cone_inter_cone`), go to light rays. This is as in Zeeman.
* `image_shadow`, `parallel_map`: the shadow of a set (the events unrelated to all of it) is
  kept, and two light rays are parallel exactly when their shadows are equal or disjoint
  (`parallel_iff_shadow`), so parallel light rays stay parallel. Zeeman used the projective
  geometry of quadric surfaces here.
* `parallelogram`: a parallelogram with two light-like sides that are not parallel goes to a
  parallelogram, because its image has opposite sides parallel and adjacent sides not.
* `step_const`: so the step `f (x + k) - f x` along a light-like `k` does not change when `x`
  moves along a light-like direction other than `k`. When space has at least two dimensions
  these directions generate spacetime (`null_avoiding_closure`), so the step is the same at
  every `x`.
* `additive_of_causal`: light-like vectors generate spacetime (`null_closure`), so `f - f 0`
  is additive. This replaces Zeeman's Lemma 5, the additive and rational part of his Lemma 4,
  and the induction over a light-like basis in his proof of the theorem.
* `affine_of_causal`: an additive map that keeps the open future cone is real-linear, by
  `SignalFrames.affine_of_spanning_signals`. This replaces Zeeman's passage from rational to
  real multiples on each light ray, where he uses that the map keeps the order along the ray.

Witnesses: `causalAuto_witness` (translations, dilations by a positive factor and spatial
isometries keep the order) and `minkowski_affine_witness` (3+1 Minkowski space). The
counterexample `plane_example`, an instance of Zeeman's example in one space dimension, keeps
the order and the clock-rate reciprocity but is not affine, so the dimension hypothesis is
needed.
-/

namespace FromAxioms.Causality

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## What a causal automorphism keeps -/

section Keep

variable {f : E × ℝ ≃ E × ℝ}

omit [InnerProductSpace ℝ E] in
/-- **The light-like relation is kept.** A bijection that keeps the order both ways keeps
the light-like relation both ways, because that relation is defined by the order
(`lightBefore_iff_order`). -/
theorem lightBefore_map (hf : CausalAuto f) (p q : E × ℝ) :
    LightBefore p q ↔ LightBefore (f p) (f q) := by
  rw [lightBefore_iff_order, lightBefore_iff_order, hf, f.injective.ne_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h z hz => ?_, fun h z hz => ?_⟩)
  · rw [← f.apply_symm_apply z] at hz ⊢
    exact (hf _ _).mp (h _ ((hf _ _).mpr hz))
  · exact (hf _ _).mpr (h _ ((hf _ _).mp hz))

omit [InnerProductSpace ℝ E] in
/-- Being unrelated is kept. -/
theorem unrelated_map (hf : CausalAuto f) (p q : E × ℝ) :
    Unrelated p q ↔ Unrelated (f p) (f q) := by
  exact and_congr (not_congr (hf p q)) (not_congr (hf q p))

omit [InnerProductSpace ℝ E] in
/-- **Light cones go to light cones.** -/
theorem image_cone (hf : CausalAuto f) (p : E × ℝ) : f '' cone p = cone (f p) := by
  ext z
  rw [f.image_eq_preimage_symm, Set.mem_preimage]
  simp only [cone, Set.mem_ofPred_eq]
  rw [lightBefore_map hf p (f.symm z), lightBefore_map hf (f.symm z) p, f.apply_symm_apply,
    f.symm_apply_eq]

/-- **Light rays go to light rays.** The line through `p` and a later light-like event `q`
is the intersection of their light cones, so it goes to the line through `f p` and `f q`. -/
theorem image_line (hf : CausalAuto f) {p q : E × ℝ} (h : LightBefore p q) :
    f '' line p (q - p) = line (f p) (f q - f p) := by
  rw [← cone_inter_cone h, Set.image_inter f.injective, image_cone hf, image_cone hf,
    cone_inter_cone ((lightBefore_map hf p q).mp h)]

omit [InnerProductSpace ℝ E] in
/-- **Shadows are kept.** The image of the shadow of a set is the shadow of its image. -/
theorem image_shadow (hf : CausalAuto f) (S : Set (E × ℝ)) :
    f '' shadow S = shadow (f '' S) := by
  ext z
  rw [f.image_eq_preimage_symm, Set.mem_preimage]
  simp only [shadow, Set.mem_ofPred_eq, Set.forall_mem_image]
  refine forall₂_congr fun p _ => ?_
  rw [unrelated_map hf, f.apply_symm_apply]

/-- **Parallel light rays stay parallel**, and rays that are not parallel stay not parallel.
The proof reads parallelism from shadows (`parallel_iff_shadow`), which `f` keeps. -/
theorem parallel_map (hf : CausalAuto f) {a b c d : E × ℝ} (hab : LightBefore a b)
    (hcd : LightBefore c d) :
    (∃ t : ℝ, d - c = t • (b - a)) ↔ (∃ t : ℝ, f d - f c = t • (f b - f a)) := by
  have null : ∀ {p q : E × ℝ}, LightBefore p q → mink (q - p) (q - p) = 0 ∧ q - p ≠ 0 :=
    fun h => ⟨((lightBefore_iff_mink _ _).mp h).1, sub_ne_zero.mpr h.1⟩
  have hab' := (lightBefore_map hf a b).mp hab
  have hcd' := (lightBefore_map hf c d).mp hcd
  rw [parallel_iff_shadow a c (null hab).1 (null hab).2 (null hcd).1 (null hcd).2,
    parallel_iff_shadow (f a) (f c) (null hab').1 (null hab').2 (null hcd').1 (null hcd').2,
    ← image_line hf hab, ← image_line hf hcd, ← image_shadow hf, ← image_shadow hf,
    (Set.image_injective.mpr f.injective).eq_iff, Set.disjoint_image_iff f.injective]

end Keep

/-! ## Parallelograms and additivity -/

section Additive

variable {f : E × ℝ ≃ E × ℝ}

omit [InnerProductSpace ℝ E] in
/-- The light-like relation depends only on the difference of the two events. -/
theorem lightBefore_shift {k : E × ℝ} (hk : LightBefore 0 k) (x : E × ℝ) :
    LightBefore x (x + k) := by
  obtain ⟨h1, h2⟩ := hk
  rw [sub_zero] at h2
  refine ⟨fun h => h1 ?_, by rw [add_sub_cancel_left]; exact h2⟩
  simpa using h

/-- **Light-like parallelograms go to parallelograms.** If `k` and `u` are future light-like
and not parallel, the images of `x`, `x + k`, `x + u` and `x + u + k` form a parallelogram.
Opposite sides are parallel light rays, so their images are parallel; adjacent sides are not
parallel, so their images are not; and then the two ways around give equal steps. -/
theorem parallelogram (hf : CausalAuto f) {k u : E × ℝ} (hk : LightBefore 0 k)
    (hu : LightBefore 0 u) (hku : ¬ ∃ c : ℝ, u = c • k) (x : E × ℝ) :
    f (x + u + k) - f (x + u) = f (x + k) - f x := by
  have hAB := lightBefore_shift hk x
  have hAC := lightBefore_shift hu x
  have hCD := lightBefore_shift hk (x + u)
  have hBD : LightBefore (x + k) (x + u + k) := by
    rw [show x + u + k = x + k + u by abel]; exact lightBefore_shift hu (x + k)
  obtain ⟨s, hs⟩ := (parallel_map hf hAB hCD).mp ⟨1, by rw [one_smul]; abel⟩
  obtain ⟨t, ht⟩ := (parallel_map hf hAC hBD).mp ⟨1, by rw [one_smul]; abel⟩
  have hn : ¬ ∃ c : ℝ, f (x + u) - f x = c • (f (x + k) - f x) := by
    rw [← parallel_map hf hAB hAC]
    rintro ⟨c, hc⟩
    exact hku ⟨c, by simpa using hc⟩
  have ha0 : f (x + k) - f x ≠ 0 := sub_ne_zero.mpr ((lightBefore_map hf _ _).mp hAB).1
  set a := f (x + k) - f x
  set b := f (x + u) - f x
  have key : (1 - t) • b = (1 - s) • a := by
    have e1 : f (x + u + k) - f x = b + s • a := by rw [← hs]; simp only [b]; abel
    have e2 : f (x + u + k) - f x = a + t • b := by rw [← ht]; simp only [a]; abel
    rw [sub_smul, sub_smul, one_smul, one_smul]
    have := e1.symm.trans e2
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  have ht1 : t = 1 := by
    by_contra h
    have h' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    exact hn ⟨(1 - t)⁻¹ * (1 - s), by rw [mul_smul, ← key, inv_smul_smul₀ h']⟩
  rw [ht1, sub_self, zero_smul] at key
  have hs1 : s = 1 := by
    rcases smul_eq_zero.mp key.symm with h | h
    · linarith [sub_eq_zero.mp h]
    · exact absurd h ha0
  rw [hs, hs1, one_smul]

/-- A nonzero light-like vector points to the future or to the past. -/
theorem lightBefore_or_neg {u : E × ℝ} (hu : mink u u = 0) (hu0 : u ≠ 0) :
    LightBefore 0 u ∨ LightBefore 0 (-u) := by
  have hs := snd_ne_zero_of_null hu hu0
  rcases hs.lt_or_gt with h | h
  · right
    rw [lightBefore_iff_mink, sub_zero, mink_neg_left, mink_neg_right, hu, neg_zero, neg_zero,
      Prod.snd_neg]
    exact ⟨rfl, neg_pos.mpr h⟩
  · left
    rw [lightBefore_iff_mink, sub_zero]
    exact ⟨hu, h⟩

/-- **The step along a light-like vector is the same everywhere.** When space has at least two
dimensions, `f (x + k) - f x = f k - f 0` for every light-like `k`. For a future `k`, the step
does not change along any light-like direction other than `k` (`parallelogram`), and those
directions generate spacetime (`null_avoiding_closure`). A past `k` is the negative of a future
one. This is the step that fails when space has one dimension (`plane_step_not_const`). -/
theorem step_const (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) {k : E × ℝ} (hk : mink k k = 0)
    (x : E × ℝ) : f (x + k) - f x = f k - f 0 := by
  have future : ∀ k : E × ℝ, LightBefore 0 k → ∀ x, f (x + k) - f x = f k - f 0 := by
    intro k hk x
    set g : E × ℝ → E × ℝ := fun y => f (y + k) - f y with hg
    have move : ∀ u : E × ℝ, mink u u = 0 → u ≠ 0 → (¬ ∃ c : ℝ, u = c • k) →
        ∀ y, g (y + u) = g y := by
      intro u hu hu0 hn y
      rcases lightBefore_or_neg hu hu0 with h | h
      · simp only [hg]
        rw [show y + u + k = y + k + u by abel, ← parallelogram hf hk h hn y]
        rw [show y + k + u = y + u + k by abel]
      · have hn' : ¬ ∃ c : ℝ, -u = c • k := by
          rintro ⟨c, hc⟩
          exact hn ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩
        have e := parallelogram hf hk h hn' (y + u)
        rw [show y + u + -u = y by abel] at e
        simp only [hg]
        rw [e]
    have all : ∀ v, v ∈ AddSubmonoid.closure
        {u : E × ℝ | mink u u = 0 ∧ u ≠ 0 ∧ ¬ ∃ c : ℝ, u = c • k} → ∀ y, g (y + v) = g y := by
      intro v hv
      induction hv using AddSubmonoid.closure_induction with
      | mem u hu => exact move u hu.1 hu.2.1 hu.2.2
      | zero => intro y; rw [add_zero]
      | add v w _ _ hv hw => intro y; rw [← add_assoc, hw, hv]
    have := all x (null_avoiding_closure hE x) 0
    simpa only [hg, zero_add] using this
  by_cases hk0 : k = 0
  · rw [hk0, add_zero, sub_self, sub_self]
  rcases lightBefore_or_neg hk hk0 with h | h
  · exact future k h x
  · have e1 := future (-k) h (x + k)
    have e2 := future (-k) h k
    rw [add_neg_cancel_right] at e1
    rw [add_neg_cancel] at e2
    rw [← neg_sub, e1, ← e2, neg_sub]

/-- **A causal automorphism is additive up to a shift**: `f (p + q) = f p + f q - f 0` when
space has at least two dimensions. Every vector is a finite sum of light-like vectors
(`null_closure`), and along each of them the step is the same everywhere (`step_const`). -/
theorem additive_of_causal (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) (p q : E × ℝ) :
    f (p + q) = f p + f q - f 0 := by
  have all : ∀ q, q ∈ AddSubmonoid.closure {u : E × ℝ | mink u u = 0} →
      ∀ p, f (p + q) = f p + f q - f 0 := by
    intro q hq
    induction hq using AddSubmonoid.closure_induction with
    | mem u hu =>
      intro p
      have e := step_const hE hf hu p
      rw [sub_eq_iff_eq_add] at e
      rw [e]; abel
    | zero => intro p; rw [add_zero]; abel
    | add v w _ _ hv hw =>
      intro p
      rw [← add_assoc, hw, hv, hw v]; abel
  exact all q (null_closure hE q) p

/-- The open future cone spans spacetime: `(0, 1)` and `(w, ‖w‖ + 1)` lie in it. -/
theorem span_future_cone :
    Submodule.span ℝ {d : E × ℝ | ‖d.1‖ < d.2} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  set T := Submodule.span ℝ {d : E × ℝ | ‖d.1‖ < d.2}
  have time : ((0 : E), (1 : ℝ)) ∈ T := Submodule.subset_span (by simp)
  have sp : ((v.1, ‖v.1‖ + 1) : E × ℝ) ∈ T :=
    Submodule.subset_span (show ‖v.1‖ < ‖v.1‖ + 1 by linarith)
  have : v = ((v.1, ‖v.1‖ + 1) : E × ℝ) + (v.2 - (‖v.1‖ + 1)) • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [this]
  exact T.add_mem sp (T.smul_mem _ time)

/-- **Zeeman's first half: a causal automorphism is affine.** When space has at least two
(finitely many) dimensions, a bijection of spacetime that keeps the order of S2 both ways is
`p ↦ f 0 + L p` for a linear map `L`. No linearity, continuity or homogeneity is assumed.
After additivity (`additive_of_causal`), real scaling comes from
`SignalFrames.affine_of_spanning_signals`, with the open future cone as the set of signal
directions and speed bound 1: an additive map that sends each such ray into the future cone is
continuous along it, hence real-linear. -/
theorem affine_of_causal (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) :
    ∃ L : (E × ℝ) →L[ℝ] (E × ℝ), ∀ p, f p = f 0 + L p := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  refine SignalFrames.affine_of_spanning_signals (s := 1) (fun p q a => ?_) one_pos
    (fun d hd t ht => ?_) span_future_cone
  · rw [additive_of_causal hE hf, additive_of_causal hE hf]; abel
  · have hb : Before 0 (t • d) := by
      simp only [Before, sub_zero, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, smul_eq_mul]
      exact mul_lt_mul_of_pos_left hd ht
    have h := (hf _ _).mp hb
    rw [Before] at h
    exact ⟨lt_of_le_of_lt (norm_nonneg _) h, by rw [one_mul]; exact h.le⟩

end Additive

/-! ## Witnesses -/

/-- **Witness.** For a linear isometry `R` of space, a factor `r > 0` and a shift `a`, the map
`p ↦ r • (R p.1, p.2) + a` keeps the order both ways. So translations, the identity, positive
dilations and rotations and reflections of space are causal automorphisms. -/
theorem causalAuto_witness (R : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : 0 < r) (a : E × ℝ) :
    ∃ f : E × ℝ ≃ E × ℝ, CausalAuto f ∧ ∀ p, f p = r • (R p.1, p.2) + a := by
  let g : E × ℝ ≃ E × ℝ :=
    { toFun := fun p => r • (R p.1, p.2) + a
      invFun := fun q => (R.symm (r⁻¹ • (q - a)).1, (r⁻¹ • (q - a)).2)
      left_inv := fun p => by
        simp only [add_sub_cancel_right, inv_smul_smul₀ hr.ne',
          LinearIsometryEquiv.symm_apply_apply]
      right_inv := fun q => by
        simp only [LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta, smul_inv_smul₀ hr.ne',
          sub_add_cancel] }
  refine ⟨g, fun p q => ?_, fun p => rfl⟩
  have e : g q - g p = r • ((R (q - p).1, (q - p).2) : E × ℝ) := by
    simp only [g, Equiv.coe_fn_mk, add_sub_add_right_eq_sub, Prod.fst_sub, Prod.snd_sub,
      map_sub, ← smul_sub, Prod.mk_sub_mk]
  rw [Before, Before, e, Prod.smul_fst, Prod.smul_snd, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs, abs_of_pos hr, smul_eq_mul]
  exact (mul_lt_mul_iff_of_pos_left hr).symm

/-- **Witness in 3+1 Minkowski space.** For three-dimensional Euclidean space, the dimension
hypothesis of `affine_of_causal` holds, and the translation by `(0, 1)` and the dilation by 2
are causal automorphisms, so its hypotheses can hold. -/
theorem minkowski_affine_witness :
    2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    (∃ f : EuclideanSpace ℝ (Fin 3) × ℝ ≃ EuclideanSpace ℝ (Fin 3) × ℝ, CausalAuto f ∧
      ∀ p, f p = p + (0, 1)) ∧
    ∃ f : EuclideanSpace ℝ (Fin 3) × ℝ ≃ EuclideanSpace ℝ (Fin 3) × ℝ, CausalAuto f ∧
      ∀ p, f p = (2 : ℝ) • p := by
  refine ⟨by simp, ?_, ?_⟩
  · obtain ⟨f, hf, he⟩ := causalAuto_witness (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      one_pos ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
    exact ⟨f, hf, fun p => by rw [he, one_smul]; rfl⟩
  · obtain ⟨f, hf, he⟩ := causalAuto_witness (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      two_pos 0
    exact ⟨f, hf, fun p => by rw [he, add_zero]; rfl⟩

/-! ## Counterexample: one space dimension -/

/-- The cube map on the real line, a bijection that keeps the order. -/
noncomputable def cubeEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective (fun x : ℝ => x ^ 3) ⟨(Odd.strictMono_pow (by decide)).injective, by
    refine (continuous_pow 3).surjective (Filter.tendsto_pow_atTop three_ne_zero) ?_
    have h := Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (α := ℝ) three_ne_zero).comp Filter.tendsto_neg_atBot_atTop)
    refine h.congr fun x => ?_
    simp only [Function.comp_apply]; ring⟩

/-- The cube map cubes. -/
theorem cubeEquiv_apply (x : ℝ) : cubeEquiv x = x ^ 3 := rfl

/-- Light coordinates on the plane: `(x, t) ↦ (t + x, t - x)`. -/
noncomputable def lightCoord : ℝ × ℝ ≃ ℝ × ℝ where
  toFun p := (p.2 + p.1, p.2 - p.1)
  invFun q := ((q.1 - q.2) / 2, (q.1 + q.2) / 2)
  left_inv p := by ext <;> dsimp only <;> ring
  right_inv q := by ext <;> dsimp only <;> ring

/-- Zeeman's map of the plane: cube each light coordinate. -/
noncomputable def planeMap : ℝ × ℝ ≃ ℝ × ℝ :=
  lightCoord.trans ((cubeEquiv.prodCongr cubeEquiv).trans lightCoord.symm)

/-- In one space dimension, `q` is after `p` exactly when both light coordinates grow. -/
theorem before_plane (p q : ℝ × ℝ) :
    Before p q ↔ (lightCoord p).1 < (lightCoord q).1 ∧ (lightCoord p).2 < (lightCoord q).2 := by
  simp only [Before, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_lt, lightCoord,
    Equiv.coe_fn_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The light coordinates of the image are the cubes of the light coordinates. -/
theorem lightCoord_planeMap (p : ℝ × ℝ) :
    lightCoord (planeMap p) = ((lightCoord p).1 ^ 3, (lightCoord p).2 ^ 3) := by
  simp only [planeMap, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map, cubeEquiv_apply]

/-- The map fixes `(0, s)` up to cubing time: it sends `(0, s)` to `(0, s ^ 3)`. -/
theorem planeMap_time (s : ℝ) : planeMap ((0 : ℝ), s) = ((0 : ℝ), s ^ 3) := by
  apply lightCoord.injective
  rw [lightCoord_planeMap]
  simp [lightCoord]

/-- **Counterexample: one space dimension.** This is an instance of Zeeman's example (1964),
which applies any two increasing homeomorphisms of the line to the two light coordinates.
Cubing each light coordinate `t + x` and `t - x` is a bijection that keeps the order both ways
and satisfies clock-rate reciprocity, yet it is not affine. So the hypothesis
`2 ≤ finrank ℝ E` of `affine_of_causal` cannot be dropped. -/
theorem plane_example :
    finrank ℝ ℝ = 1 ∧ CausalAuto planeMap ∧ ClockReciprocity planeMap ∧
    ¬ ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ∀ p, planeMap p = planeMap 0 + L p := by
  have mono : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)
  have h0 : planeMap 0 = 0 := by
    have h := planeMap_time 0
    rw [zero_pow three_ne_zero] at h
    exact h
  have h1 : planeMap ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
    simpa using planeMap_time 1
  refine ⟨Module.finrank_self ℝ, fun p q => ?_, ?_, ?_⟩
  · rw [before_plane, before_plane, lightCoord_planeMap, lightCoord_planeMap, mono.lt_iff_lt,
      mono.lt_iff_lt]
  · have h0' : planeMap.symm 0 = 0 := by rw [Equiv.symm_apply_eq, h0]
    have h1' : planeMap.symm ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
      rw [Equiv.symm_apply_eq, h1]
    simp only [ClockReciprocity, rate]
    rw [h0, h1, h0', h1']
  · rintro ⟨L, hL⟩
    have e1 := hL ((0 : ℝ), 1)
    have e2 := hL ((0 : ℝ), 2)
    rw [h0, zero_add, h1] at e1
    rw [h0, zero_add, planeMap_time,
      show ((0 : ℝ), (2 : ℝ)) = (2 : ℝ) • ((0 : ℝ), (1 : ℝ)) by simp, L.map_smul, ← e1] at e2
    have := congrArg Prod.snd e2
    norm_num at this

/-- The map on the light ray through the origin with `x = t`: `(s, s) ↦ (4 s ^ 3, 4 s ^ 3)`. -/
theorem planeMap_light (s : ℝ) : planeMap (s, s) = (4 * s ^ 3, 4 * s ^ 3) := by
  apply lightCoord.injective
  rw [lightCoord_planeMap]
  simp only [lightCoord, Equiv.coe_fn_mk, sub_self, Prod.mk.injEq]
  constructor <;> ring

/-- **The step along a light-like vector changes in one space dimension.** For the map of
`plane_example` and the light-like `k = (1, 1)`, the step from `k` to `2 k` is `(28, 28)`,
while the step from `0` to `k` is `(4, 4)`. So the conclusion of `step_const` fails without
its dimension hypothesis. -/
theorem plane_step_not_const :
    mink ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ)) = 0 ∧
    planeMap (((1 : ℝ), (1 : ℝ)) + ((1 : ℝ), (1 : ℝ))) - planeMap ((1 : ℝ), (1 : ℝ)) ≠
      planeMap ((1 : ℝ), (1 : ℝ)) - planeMap 0 := by
  refine ⟨by simp [mink], ?_⟩
  have h2 : (((1 : ℝ), (1 : ℝ)) + ((1 : ℝ), (1 : ℝ))) = ((2 : ℝ), (2 : ℝ)) := by
    ext <;> norm_num
  have h0 : (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) := rfl
  rw [h2, h0, planeMap_light, planeMap_light, planeMap_light]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

end FromAxioms.Causality
