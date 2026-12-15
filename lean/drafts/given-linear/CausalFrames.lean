import Mathlib
import FromAxioms.SignalFrames
import FromAxioms.Wigner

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
/-- Clock-rate reciprocity, an extra input motivated by S1: the clock at rest at the origin of
either frame is found by the other frame to take the same time for one tick. The group reading
of S1 alone does not give it: the dilations `p ↦ r • p + a` form a group that treats every
frame alike, and they break it (`dilation_not_reciprocal` in M3). It fixes the dilation that
Zeeman's theorem leaves open. It differs from the velocity reciprocity of Berzi and Gorini
(1969), doi:10.1063/1.1665000, which they derive rather than assume. -/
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

/-!
# Zeeman's theorem and the unit of time

This part finishes the proof of Zeeman's theorem (E. C. Zeeman, Causality implies the Lorentz
group, J. Math. Phys. 5, 490 (1964), doi:10.1063/1.1704140). Zeeman proved it for 3+1
dimensions; here it is proved whenever space has finite dimension at least 2: a bijection of
spacetime that keeps the order of S2 both ways is a translation times a dilation times a
Lorentz map that keeps the direction of time. One more input, clock-rate reciprocity (motivated
by S1 but not implied by its group reading), removes the dilation.

* `conformal_of_null`: a linear map that sends light-like vectors to light-like vectors
  multiplies the Minkowski product by a constant. Zeeman states this step in one sentence;
  here it is proved by testing the map on the light-like vectors `(x, ‖x‖)` and `(-x, ‖x‖)`
  and polarizing.
* `zeeman`: Zeeman's theorem, `f p = f 0 + √lam • Λ p` with `lam > 0` and `Λ` a Lorentz map
  that keeps the direction of time. The linear part comes from `affine_of_causal`.
* `future_iff_mink_neg`: two time-like vectors point the same way in time exactly when their
  Minkowski product is negative (the reverse Cauchy-Schwarz inequality).
* `poincare_of_causal`: with clock-rate reciprocity the dilation factor is 1, so every such
  change of frame is a Poincaré map `p ↦ Λ p + a`. The two clock rates are `√lam γ` and
  `γ / √lam` with `γ = (Λ (0, 1)).2`, and they agree only when `lam = 1`.
* Witnesses: `lorentz_causalAuto` (every affine bijection whose linear part is a Lorentz map
  that keeps the direction of time satisfies both hypotheses), `boost_witness` and
  `minkowski_lorentz_witness` (a boost at speed 3/5, in any space that contains a unit vector
  and in 3+1 dimensions).
* Counterexamples: `dilation_not_reciprocal` (doubling every coordinate keeps the order but
  breaks clock-rate reciprocity and is not a Poincaré map, so that hypothesis is needed) and
  `plane_not_poincare` (in one space dimension Zeeman's example satisfies both hypotheses and
  is not a Poincaré map, so the dimension hypothesis is needed).

Spatial orientation is not fixed: reflections of space satisfy every hypothesis
(`reflection_witness`, and `minkowski_reflection_witness` for `(x, t) ↦ (-x, t)` in 3+1).
-/

namespace FromAxioms.Causality

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Linear maps that keep light-like vectors -/

/-- The product of the unit time vector with any vector is minus its time part. -/
theorem mink_time_left (w : E × ℝ) : mink ((0 : E), (1 : ℝ)) w = -w.2 := by
  simp [mink]

/-- The unit time vector has Minkowski square `-1`. -/
theorem mink_time_time : mink ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ)) = -1 := by
  simp [mink]

/-- **Linear maps that keep light-like vectors are conformal.** A linear map of spacetime that
sends every light-like vector to a light-like vector multiplies the Minkowski product by a
constant `lam`. The proof tests the map on `(x, ‖x‖)` and `(-x, ‖x‖)`, which are light-like,
to find the square of each space vector and its product with the time axis, and then
polarizes. -/
theorem conformal_of_null (L : (E × ℝ) →ₗ[ℝ] (E × ℝ))
    (h : ∀ v, mink v v = 0 → mink (L v) (L v) = 0) :
    ∃ lam : ℝ, ∀ v w, mink (L v) (L w) = lam * mink v w := by
  set T : E × ℝ := ((0 : E), (1 : ℝ)) with hT
  set c := mink (L T) (L T) with hc
  have space : ∀ x : E, mink (L (x, 0)) (L (x, 0)) = -c * ‖x‖ ^ 2 ∧
      mink (L (x, 0)) (L T) = 0 := by
    intro x
    have e1 := h ((x, ‖x‖) : E × ℝ) (by rw [mink_self]; simp)
    have e2 := h ((-x, ‖x‖) : E × ℝ) (by rw [mink_self]; simp)
    rw [show ((x, ‖x‖) : E × ℝ) = ((x, 0) : E × ℝ) + ‖x‖ • T by ext <;> simp [hT]] at e1
    rw [show ((-x, ‖x‖) : E × ℝ) = -((x, 0) : E × ℝ) + ‖x‖ • T by ext <;> simp [hT]] at e2
    simp only [map_add, map_smul, map_neg, mink_add_left, mink_add_right, mink_smul_left,
      mink_smul_right, mink_neg_left, mink_neg_right, mink_symm (L T) (L (x, 0))] at e1 e2
    have hb : mink (L (x, 0)) (L T) = 0 := by
      by_cases hx : x = 0
      · subst hx
        rw [show ((0 : E), (0 : ℝ)) = 0 from rfl, map_zero]
        simp [mink]
      · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        have : ‖x‖ * mink (L (x, 0)) (L T) = 0 := by linear_combination (e1 - e2) / 4
        exact (mul_eq_zero.mp this).resolve_left hr
    exact ⟨by linear_combination (e1 + e2) / 2, hb⟩
  have quad : ∀ v, mink (L v) (L v) = -c * mink v v := by
    intro v
    obtain ⟨h1, h2⟩ := space v.1
    have hv : v = ((v.1, 0) : E × ℝ) + v.2 • T := by ext <;> simp [hT]
    rw [mink_self v]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, mink_add_left, mink_add_right, mink_smul_left,
      mink_smul_right, mink_symm (L T) (L (v.1, 0))]
    linear_combination h1 + 2 * v.2 * h2
  refine ⟨-c, fun v w => ?_⟩
  have e := quad (v + w)
  simp only [map_add, mink_add_left, mink_add_right, quad v, quad w, mink_symm (L w) (L v),
    mink_symm w v] at e
  linear_combination e / 2

/-! ## Zeeman's theorem -/

section Zeeman

variable {f : E × ℝ ≃ E × ℝ}

/-- **Zeeman's theorem.** Zeeman (1964) proved this for 3+1 dimensions; here it is proved
whenever space has finite dimension at least 2. A bijection of spacetime that keeps the order
of S2 both ways is `p ↦ f 0 + √lam • Λ p` with `lam > 0` and `Λ` a linear map that keeps the
Minkowski product and the direction of time: a translation times a dilation times an
orthochronous Lorentz map. Linearity comes from `affine_of_causal`; the linear part keeps
light-like vectors (`lightBefore_map`), so it is conformal (`conformal_of_null`), and since it
keeps the future cone the factor is positive. -/
theorem zeeman (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ),
      (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧ 0 < (Λ (0, 1)).2 ∧
      ∀ p, f p = f 0 + Real.sqrt lam • Λ p := by
  obtain ⟨L, hL⟩ := affine_of_causal hE hf
  have step : ∀ p q, f q - f p = L (q - p) := by
    intro p q; rw [hL p, hL q, map_sub]; abel
  have null : ∀ v, mink v v = 0 → mink (L v) (L v) = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]; simp [mink]
    rcases lightBefore_or_neg hv hv0 with h | h
    · have := ((lightBefore_iff_mink _ _).mp ((lightBefore_map hf 0 v).mp h)).1
      rwa [step, sub_zero] at this
    · have := ((lightBefore_iff_mink _ _).mp ((lightBefore_map hf 0 (-v)).mp h)).1
      rwa [step, sub_zero, map_neg, mink_neg_left, mink_neg_right, neg_neg] at this
  obtain ⟨lam, hlam⟩ := conformal_of_null (L : (E × ℝ) →ₗ[ℝ] (E × ℝ)) null
  have hlam' : ∀ v w, mink (L v) (L w) = lam * mink v w := fun v w => hlam v w
  have hT : Before 0 ((0 : E), (1 : ℝ)) := by simp [Before]
  have hT' := (before_iff _ _).mp ((hf _ _).mp hT)
  rw [step, sub_zero, hlam', mink_time_time] at hT'
  have hlam0 : 0 < lam := by linarith [hT'.1]
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hss : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * lam = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hlam0.le, inv_mul_cancel₀ hlam0.ne']
  refine ⟨lam, hlam0, (Real.sqrt lam)⁻¹ • L, fun v w => ?_, ?_, fun p => ?_⟩
  · simp only [smul_apply, mink_smul_left, mink_smul_right, hlam']
    linear_combination (mink v w) * hss
  · simp only [smul_apply, Prod.smul_snd, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hs) hT'.2
  · rw [smul_apply, smul_inv_smul₀ hs.ne', hL p]

/-- **Reverse Cauchy-Schwarz.** Two time-like vectors point the same way in time exactly when
their Minkowski product is negative. -/
theorem future_iff_mink_neg {v w : E × ℝ} (hv : mink v v < 0) (hw : mink w w < 0) :
    (0 < v.2 ↔ 0 < w.2) ↔ mink v w < 0 := by
  rw [mink_self] at hv hw
  have hv' : ‖v.1‖ < |v.2| := by
    have := sq_lt_sq.mp (by linarith : ‖v.1‖ ^ 2 < v.2 ^ 2); rwa [abs_norm] at this
  have hw' : ‖w.1‖ < |w.2| := by
    have := sq_lt_sq.mp (by linarith : ‖w.1‖ ^ 2 < w.2 ^ 2); rwa [abs_norm] at this
  have hp : ‖v.1‖ * ‖w.1‖ < |v.2 * w.2| := by
    rw [abs_mul]; exact mul_lt_mul'' hv' hw' (norm_nonneg _) (norm_nonneg _)
  have hi := abs_le.mp (abs_real_inner_le_norm v.1 w.1)
  have hv0 : v.2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hv'; linarith [norm_nonneg v.1]
  have hw0 : w.2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hw'; linarith [norm_nonneg w.1]
  rw [mink]
  rcases hv0.lt_or_gt with a | a <;> rcases hw0.lt_or_gt with b | b
  · rw [abs_of_pos (mul_pos_of_neg_of_neg a b)] at hp
    exact iff_of_true ⟨fun h => (lt_asymm h a).elim, fun h => (lt_asymm h b).elim⟩
      (by linarith [hi.2])
  · rw [abs_of_neg (mul_neg_of_neg_of_pos a b)] at hp
    exact iff_of_false (fun h => (lt_asymm (h.mpr b) a).elim)
      (not_lt.mpr (by linarith [hi.1]))
  · rw [abs_of_neg (mul_neg_of_pos_of_neg a b)] at hp
    exact iff_of_false (fun h => (lt_asymm (h.mp a) b).elim)
      (not_lt.mpr (by linarith [hi.1]))
  · rw [abs_of_pos (mul_pos a b)] at hp
    exact iff_of_true ⟨fun _ => b, fun _ => a⟩ (by linarith [hi.2])

/-- **Clock-rate reciprocity fixes the unit: every change of frame is a Poincaré map.** When
space has at least two (finitely many) dimensions, a bijection of spacetime that keeps the
order of S2 both ways and satisfies clock-rate reciprocity is `p ↦ f 0 + Λ p` with `Λ` a
linear map that keeps the Minkowski product and the direction of time. By `zeeman`,
`f p = f 0 + √lam • Λ p`; then the new frame finds the old clock ticking at `√lam γ` and the
old frame finds the new clock ticking at `γ / √lam`, with `γ = (Λ (0, 1)).2 > 0`, so
reciprocity gives `lam = 1`. -/
theorem poincare_of_causal (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f)
    (hr : ClockReciprocity f) :
    ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
      0 < (Λ (0, 1)).2 ∧ ∀ p, f p = f 0 + Λ p := by
  obtain ⟨lam, hlam, Λ, hΛ, ht, hfΛ⟩ := zeeman hE hf
  set s := Real.sqrt lam with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  set T : E × ℝ := ((0 : E), (1 : ℝ)) with hT
  have step : ∀ p q, f q - f p = s • Λ (q - p) := by
    intro p q; rw [hfΛ p, hfΛ q, map_sub, smul_sub]; abel
  have r1 : rate f = s * (Λ T).2 := by
    rw [rate, step, sub_zero, Prod.smul_snd, smul_eq_mul]
  set u := f.symm T - f.symm 0 with hu_def
  have hu : s • Λ u = T := by rw [← step, f.apply_symm_apply, f.apply_symm_apply, sub_zero]
  have r2 : rate f.symm = (Λ T).2 / s := by
    have e := hΛ u T
    rw [show Λ u = s⁻¹ • T by rw [← hu, inv_smul_smul₀ hs.ne'], mink_smul_left, mink_time_left,
      mink_symm, mink_time_left] at e
    show u.2 = _
    rw [div_eq_inv_mul]
    linarith
  have hs1 : s = 1 := by
    have h : s * (Λ T).2 = (Λ T).2 / s := by rw [← r1, ← r2]; exact hr
    rw [eq_div_iff hs.ne'] at h
    have h2 : (s * s - 1) * (Λ T).2 = 0 := by linear_combination h
    have h3 : s * s = 1 := by
      have := (mul_eq_zero.mp h2).resolve_right ht.ne'; linarith
    exact (mul_self_eq_one_iff.mp h3).resolve_right (by linarith)
  exact ⟨Λ, hΛ, ht, fun p => by rw [hfΛ p, hs1, one_smul]⟩

end Zeeman

/-! ## Witnesses -/

/-- **Witness: Poincaré maps satisfy both hypotheses.** Every bijection `p ↦ Λ p + a` whose
linear part `Λ` keeps the Minkowski product and the direction of time keeps the order of S2
both ways and satisfies clock-rate reciprocity. When space is finite-dimensional, where every
such `Λ` is invertible, `poincare_of_causal` therefore describes exactly the changes of frame
that meet its hypotheses. -/
theorem lorentz_causalAuto (Λ : (E × ℝ) →ₗ[ℝ] (E × ℝ))
    (hΛ : ∀ v w, mink (Λ v) (Λ w) = mink v w) (ht : 0 < (Λ (0, 1)).2) (a : E × ℝ)
    (f : E × ℝ ≃ E × ℝ) (hf : ∀ p, f p = Λ p + a) :
    CausalAuto f ∧ ClockReciprocity f := by
  set T : E × ℝ := ((0 : E), (1 : ℝ)) with hT
  have step : ∀ p q, f q - f p = Λ (q - p) := by
    intro p q; rw [hf, hf, map_sub]; abel
  have hT2 : (0 : ℝ) < T.2 := by simp [hT]
  refine ⟨fun p q => ?_, ?_⟩
  · rw [before_iff, before_iff, step, hΛ]
    by_cases hd : mink (q - p) (q - p) < 0
    · have h1 := future_iff_mink_neg (v := T) (by rw [hT, mink_time_time]; norm_num) hd
      have h2 := future_iff_mink_neg (v := Λ T) (by rw [hΛ, hT, mink_time_time]; norm_num)
        (by rw [hΛ]; exact hd)
      rw [hΛ] at h2
      simp only [hT2, ht, true_iff] at h1 h2
      exact and_congr Iff.rfl (h1.trans h2.symm)
    · exact iff_of_false (fun h => hd h.1) (fun h => hd h.1)
  · show (f T - f 0).2 = (f.symm T - f.symm 0).2
    rw [step, sub_zero]
    have hu : Λ (f.symm T - f.symm 0) = T := by
      rw [← step, f.apply_symm_apply, f.apply_symm_apply, sub_zero]
    have e := hΛ (f.symm T - f.symm 0) T
    rw [hu, hT, mink_time_left, mink_symm, mink_time_left] at e
    linarith

/-- The boost along a unit vector `e` at speed 3/5, with time dilation factor `γ = 5/4`:
`(x, t) ↦ (x + (⟪e, x⟫ / 4 + 3 t / 4) e, 5 t / 4 + 3 ⟪e, x⟫ / 4)`. -/
noncomputable def boost (e : E) : (E × ℝ) →ₗ[ℝ] (E × ℝ) where
  toFun p := (p.1 + ((1 / 4) * ⟪e, p.1⟫_ℝ + (3 / 4) * p.2) • e,
    (5 / 4) * p.2 + (3 / 4) * ⟪e, p.1⟫_ℝ)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; module
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
  map_smul' c p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      ring

/-- The boost applied to a vector. -/
theorem boost_apply (e : E) (p : E × ℝ) :
    boost e p = (p.1 + ((1 / 4) * ⟪e, p.1⟫_ℝ + (3 / 4) * p.2) • e,
      (5 / 4) * p.2 + (3 / 4) * ⟪e, p.1⟫_ℝ) := rfl

/-- The boost along `-e` undoes the boost along `e`. -/
theorem boost_neg_boost {e : E} (he : ‖e‖ = 1) (p : E × ℝ) : boost (-e) (boost e p) = p := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  ext
  · simp only [boost_apply, inner_add_right, inner_smul_right, inner_neg_left, hee]
    module
  · simp only [boost_apply, inner_add_right, inner_smul_right, inner_neg_left, hee]
    ring

/-- The boost keeps the Minkowski product. -/
theorem mink_boost {e : E} (he : ‖e‖ = 1) (v w : E × ℝ) :
    mink (boost e v) (boost e w) = mink v w := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [mink, boost_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hee, real_inner_comm e, conj_trivial]
  ring

/-- **Witness: a boost.** For a unit vector `e`, the boost at speed 3/5 along `e` keeps the
order of S2 both ways and satisfies clock-rate reciprocity, and it sends the clock at rest at
the origin, one tick later, to `((3/4) e, 5/4)`: the new frame sees it move at speed 3/5 and
tick slower by the factor 5/4. -/
theorem boost_witness {e : E} (he : ‖e‖ = 1) :
    ∃ f : E × ℝ ≃ E × ℝ, CausalAuto f ∧ ClockReciprocity f ∧
      f ((0 : E), (1 : ℝ)) = ((3 / 4 : ℝ) • e, 5 / 4) := by
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  let f : E × ℝ ≃ E × ℝ :=
    { toFun := boost e
      invFun := boost (-e)
      left_inv := boost_neg_boost he
      right_inv := fun p => by
        have := boost_neg_boost he' p
        rwa [neg_neg] at this }
  have ht : 0 < (boost e ((0 : E), (1 : ℝ))).2 := by
    rw [boost_apply]; simp only [inner_zero_right]; norm_num
  obtain ⟨h1, h2⟩ := lorentz_causalAuto (boost e) (mink_boost he) ht 0 f
    (fun p => (add_zero _).symm)
  refine ⟨f, h1, h2, ?_⟩
  show boost e ((0 : E), (1 : ℝ)) = _
  rw [boost_apply]
  ext <;> simp only [inner_zero_right] <;> norm_num

/-- **Witness in 3+1 Minkowski space.** For three-dimensional Euclidean space the dimension
hypothesis holds, and a boost at speed 3/5 along the first axis meets the hypotheses of
`poincare_of_causal` while moving the clock at rest at the origin. -/
theorem minkowski_lorentz_witness :
    2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    ∃ f : EuclideanSpace ℝ (Fin 3) × ℝ ≃ EuclideanSpace ℝ (Fin 3) × ℝ,
      CausalAuto f ∧ ClockReciprocity f ∧
      f (0, 1) = ((3 / 4 : ℝ) • EuclideanSpace.single 0 1, 5 / 4) := by
  refine ⟨by simp, boost_witness ?_⟩
  simp

/-- **Witness: reflections and rotations of space.** For any linear isometry `R` of space, the
map `(x, t) ↦ (R x, t)` keeps the order of S2 both ways and satisfies clock-rate reciprocity.
With `R` a reflection this shows that the hypotheses do not fix the orientation of space. -/
theorem reflection_witness (R : E ≃ₗᵢ[ℝ] E) :
    ∃ f : E × ℝ ≃ E × ℝ, CausalAuto f ∧ ClockReciprocity f ∧ ∀ p, f p = (R p.1, p.2) := by
  let Λ : (E × ℝ) →ₗ[ℝ] (E × ℝ) := (R.toLinearEquiv : E →ₗ[ℝ] E).prodMap LinearMap.id
  have hΛ : ∀ p, Λ p = (R p.1, p.2) := fun p => rfl
  let f : E × ℝ ≃ E × ℝ := R.toLinearEquiv.toEquiv.prodCongr (Equiv.refl ℝ)
  have hf : ∀ p, f p = Λ p + 0 := fun p => by rw [add_zero]; rfl
  obtain ⟨h1, h2⟩ := lorentz_causalAuto Λ (fun v w => by simp [mink, hΛ]) (by simp [hΛ]) 0 f hf
  exact ⟨f, h1, h2, fun p => rfl⟩

/-- **Witness in 3+1: a reflection.** In three-dimensional Euclidean space the point reflection
`(x, t) ↦ (-x, t)`, which reverses the orientation of space, keeps the order of S2 both ways
and satisfies clock-rate reciprocity. -/
theorem minkowski_reflection_witness :
    ∃ f : EuclideanSpace ℝ (Fin 3) × ℝ ≃ EuclideanSpace ℝ (Fin 3) × ℝ,
      CausalAuto f ∧ ClockReciprocity f ∧ ∀ p, f p = (-p.1, p.2) := by
  obtain ⟨f, h1, h2, h3⟩ := reflection_witness (LinearIsometryEquiv.neg ℝ :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  exact ⟨f, h1, h2, fun p => by rw [h3]; rfl⟩

/-! ## Counterexamples -/

/-- **Counterexample: the unit condition is needed.** Doubling every coordinate keeps the
order of S2 both ways, but the new frame finds a resting clock ticking at rate 2 while the old
frame finds the new resting clock ticking at rate 1/2. It is not a Poincaré map: no linear
map that keeps the Minkowski product gives it, since it doubles the time vector. This holds
for every space, including those of dimension at least 2, so clock-rate reciprocity cannot be
dropped from `poincare_of_causal`. -/
theorem dilation_not_reciprocal :
    ∃ f : E × ℝ ≃ E × ℝ, (∀ p, f p = (2 : ℝ) • p) ∧ CausalAuto f ∧ rate f = 2 ∧
      rate f.symm = 1 / 2 ∧ ¬ ClockReciprocity f ∧
      ¬ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
        ∀ p, f p = f 0 + Λ p := by
  obtain ⟨f, hf, he⟩ := causalAuto_witness (LinearIsometryEquiv.refl ℝ E) two_pos 0
  have he' : ∀ p, f p = (2 : ℝ) • p := fun p => by rw [he, add_zero]; rfl
  have r1 : rate f = 2 := by simp [rate, he']
  have h0 : f.symm 0 = 0 := by rw [Equiv.symm_apply_eq, he', smul_zero]
  have h1 : f.symm ((0 : E), (1 : ℝ)) = ((0 : E), (1 / 2 : ℝ)) := by
    rw [Equiv.symm_apply_eq, he']; ext <;> simp
  have r2 : rate f.symm = 1 / 2 := by
    simp only [rate, h0, h1, sub_zero]
  refine ⟨f, he', hf, r1, r2, fun h => ?_, ?_⟩
  · rw [ClockReciprocity, r1, r2] at h
    norm_num at h
  · rintro ⟨Λ, hΛ, hfΛ⟩
    have hT : Λ ((0 : E), (1 : ℝ)) = (2 : ℝ) • ((0 : E), (1 : ℝ)) := by
      have := hfΛ ((0 : E), (1 : ℝ))
      rw [he', he', smul_zero, zero_add] at this
      exact this.symm
    have e := hΛ ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ))
    rw [hT, mink_smul_left, mink_smul_right, mink_time_time] at e
    norm_num at e

/-- **Counterexample: the dimension condition is needed.** In one space dimension, Zeeman's
map of `plane_example` keeps the order both ways and satisfies clock-rate reciprocity, but it
is not of the form `p ↦ f 0 + Λ p` for any linear `Λ`, let alone a Lorentz map. -/
theorem plane_not_poincare :
    CausalAuto planeMap ∧ ClockReciprocity planeMap ∧
    ¬ ∃ Λ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
      0 < (Λ (0, 1)).2 ∧ ∀ p, planeMap p = planeMap 0 + Λ p := by
  obtain ⟨_, h1, h2, h3⟩ := plane_example
  exact ⟨h1, h2, fun ⟨Λ, _, _, hΛ⟩ => h3 ⟨Λ, hΛ⟩⟩

end FromAxioms.Causality

/-!
# S1, S2 and clock-rate reciprocity for a group of changes of frame, for any top speed

This part states the result for a whole group of changes of frame, for any top speed `c`, and
in 3+1 dimensions in the matrix language of `Wigner`.

S2 with top speed `c` is read as the order `BeforeC c p q`: `q` can be reached from `p` by a
signal slower than `c`. Measuring time in units of length, `(x, t) ↦ (x, c t)`, carries it to
the order `Before` for speed 1 (`beforeC_iff`), so the results for speed 1 apply. Reading S2
as this order also assumes that every speed below `c` is possible in every direction (see the
first module docstring).

`Relativity c G` reads S1 and S2 for a group `G` of one-to-one maps of all events onto all
events. Each member keeps the order one way: an event that one frame finds reachable by a
signal slower than `c`, the other frame finds so too (S2, the same top speed in every frame).
Each member also meets clock-rate reciprocity, an extra input that is not part of S1 or S2.
That `G` is a group (S1, no
frame is preferred) makes the inverse of a member a member, and so gives the order both ways.

* `poincare_of_speed`, `poincare_of_relativity`: when space has at least two (finitely many)
  dimensions, every member is `p ↦ g 0 + Λ p` with `Λ` linear, keeping `‖x‖² - c² t²` and the
  direction of time. Of the group laws only closure under inverses is used.
* `isFrame_of_interval`: a 4×4 matrix that keeps the interval of every vector is a Lorentz
  matrix (polarization).
* `poincare_3d`: in 3+1 dimensions the matrix of `Λ` in the coordinates `(c t, x, y, z)` lies in
  `Wigner.timeKeeping`.
* `poincareGroup`, `relativity_poincareGroup`, `le_poincareGroup`, `relativity_iff`: in 3+1
  dimensions the maps `p ↦ Λ p + a` with such a matrix form a group that meets `Relativity c`,
  and a group meets `Relativity c` exactly when it lies inside this one.
* Witness `poincare_relativity`: this group meets every hypothesis and contains a boost at
  speed `3c/5`.
* Counterexamples: `galilean_not_relativity` (a Galilean boost keeps clock rates but breaks
  S2), `one_way_example` (a map that keeps the order one way and keeps clock rates, while its
  inverse breaks the order and the map is not a Poincaré map: closure under inverses is
  needed), `dilation_not_relativity` (the dilations form a group that keeps the order but not
  clock rates: reciprocity is needed) and `plane_relativity` (in one space dimension a group
  that meets `Relativity 1` contains Zeeman's map, which is not affine: the dimension condition
  is needed).

The orientation of space is not fixed: the reflection `(x, y, z, t) ↦ (-x, -y, -z, t)`, whose
matrix has determinant `-1`, lies in the Poincaré group for every `c`, which meets
`Relativity c` (`reflection_mem_poincareGroup`, `relativity_poincareGroup`).
-/

namespace FromAxioms.Causality

open Module Matrix
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Any top speed -/

/-- S2 with top speed `c`: `q` can be reached from `p` by a signal slower than `c`, that is,
`q` lies strictly inside the future light cone of `p` for the speed `c`. -/
def BeforeC (c : ℝ) (p q : E × ℝ) : Prop := ‖(q - p).1‖ < c * (q - p).2

/-- The Minkowski product for top speed `c`: `⟪x, y⟫ - c² s t`. On a vector `(x, t)` with
itself it gives `‖x‖² - c² t²` (`minkC_self`). -/
def minkC (c : ℝ) (v w : E × ℝ) : ℝ := ⟪v.1, w.1⟫_ℝ - c ^ 2 * (v.2 * w.2)

/-- Time measured in units of length: `(x, t) ↦ (x, c t)`. -/
noncomputable def stretch (c : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.id ℝ E).prodMap (c • ContinuousLinearMap.id ℝ ℝ)

/-- The time stretch applied to an event. -/
theorem stretch_apply (c : ℝ) (p : E × ℝ) : stretch c p = (p.1, c * p.2) := rfl

/-- Stretching by `1 / c` and then by `c` does nothing. -/
theorem stretch_inv {c : ℝ} (hc : c ≠ 0) (p : E × ℝ) : stretch c (stretch c⁻¹ p) = p := by
  rw [stretch_apply, stretch_apply, mul_inv_cancel_left₀ hc]

/-- Stretching by `c` and then by `1 / c` does nothing. -/
theorem inv_stretch {c : ℝ} (hc : c ≠ 0) (p : E × ℝ) : stretch c⁻¹ (stretch c p) = p := by
  rw [stretch_apply, stretch_apply, inv_mul_cancel_left₀ hc]

/-- The stretch sends the unit time vector to `c` times it. -/
theorem stretch_time (c : ℝ) : stretch c ((0 : E), (1 : ℝ)) = c • ((0 : E), (1 : ℝ)) := by
  rw [stretch_apply]; ext <;> simp

/-- **The time stretch carries the order for speed `c` to the order for speed 1.** -/
theorem beforeC_iff (c : ℝ) (p q : E × ℝ) :
    BeforeC c p q ↔ Before (stretch c p) (stretch c q) := by
  rw [BeforeC, Before, ← map_sub, stretch_apply]

omit [InnerProductSpace ℝ E] in
/-- For top speed 1 the two orders agree. -/
theorem beforeC_one (p q : E × ℝ) : BeforeC 1 p q ↔ Before p q := by
  rw [BeforeC, Before, one_mul]

/-- The product for speed `c` is the product for speed 1 after the time stretch. -/
theorem minkC_eq (c : ℝ) (v w : E × ℝ) : minkC c v w = mink (stretch c v) (stretch c w) := by
  simp only [minkC, mink, stretch_apply]; ring

/-- The product for speed `c` of a vector with itself is `‖x‖² - c² t²`. -/
theorem minkC_self (c : ℝ) (v : E × ℝ) : minkC c v v = ‖v.1‖ ^ 2 - c ^ 2 * v.2 ^ 2 := by
  rw [minkC, real_inner_self_eq_norm_sq]; ring

/-- For speed 1 the two products agree. -/
theorem minkC_one (v w : E × ℝ) : minkC 1 v w = mink v w := by
  simp only [minkC, mink, one_pow, one_mul]

/-! ## S1, S2 and clock-rate reciprocity for a group of changes of frame -/

/-- **S1 and S2 for a group of changes of frame, with clock-rate reciprocity.** The changes
of frame are the members of a group `G` of one-to-one maps of all events onto all events.
That they form a group reads S1: the inverse of a change of frame, and two changes in a row,
are changes of frame, so no frame is preferred. The fields read S2 with top speed `c`, and
add clock-rate reciprocity, which is not part of S1 or S2 (`dilation_not_relativity`). -/
structure Relativity (c : ℝ) (G : Subgroup (Equiv.Perm (E × ℝ))) : Prop where
  /-- The top speed is positive. -/
  speed : 0 < c
  /-- S2, the same top speed in every frame: if one frame finds that `q` can be reached from
  `p` by a signal slower than `c`, the other frame finds so too. Reading S2 as this order also
  assumes that every speed below `c` is possible in every direction (see the first module
  docstring). -/
  influence : ∀ g ∈ G, ∀ p q, BeforeC c p q → BeforeC c (g p) (g q)
  /-- Clock-rate reciprocity, an extra input motivated by S1 (see `ClockReciprocity`): the
  clock at rest at the origin of either frame is found by the other frame to take the same time
  for one tick. -/
  reciprocity : ∀ g ∈ G, rate g = rate ⇑g⁻¹

/-- The time stretch as a bijection. -/
noncomputable def stretchEquiv {c : ℝ} (hc : c ≠ 0) : E × ℝ ≃ E × ℝ where
  toFun := stretch c
  invFun := stretch c⁻¹
  left_inv := inv_stretch hc
  right_inv := stretch_inv hc

/-- A change of frame for top speed `c`, rewritten in units where the top speed is 1:
`p ↦ stretch c (g (stretch c⁻¹ p))`. -/
noncomputable def rescale {c : ℝ} (hc : c ≠ 0) (g : E × ℝ ≃ E × ℝ) : E × ℝ ≃ E × ℝ :=
  ((stretchEquiv hc).symm.trans g).trans (stretchEquiv hc)

/-- The rescaled change of frame applied to an event. -/
theorem rescale_apply {c : ℝ} (hc : c ≠ 0) (g : E × ℝ ≃ E × ℝ) (p : E × ℝ) :
    rescale hc g p = stretch c (g (stretch c⁻¹ p)) := rfl

/-- **One-way influence for a map and its inverse gives the two-way order.** If `g` and its
inverse both keep the order for speed `c`, the rescaled map keeps the order for speed 1 both
ways. -/
theorem causalAuto_rescale {c : ℝ} (hc : c ≠ 0) {g : E × ℝ ≃ E × ℝ}
    (h1 : ∀ p q, BeforeC c p q → BeforeC c (g p) (g q))
    (h2 : ∀ p q, BeforeC c p q → BeforeC c (g.symm p) (g.symm q)) :
    CausalAuto (rescale hc g) := by
  intro p q
  rw [rescale_apply, rescale_apply, ← beforeC_iff]
  conv_lhs => rw [← stretch_inv hc p, ← stretch_inv hc q, ← beforeC_iff]
  refine ⟨h1 _ _, fun h => ?_⟩
  have := h2 _ _ h
  rwa [g.symm_apply_apply, g.symm_apply_apply] at this

/-- When the rescaled map is affine, rescaling does not change the clock rate: the clock
rate is the time part of the image of the unit time vector under the linear part, and the
stretch scales both the tick and its image by `c`. -/
theorem rate_rescale {c : ℝ} (hc : c ≠ 0) (g : E × ℝ ≃ E × ℝ) {L : (E × ℝ) →L[ℝ] (E × ℝ)}
    (hL : ∀ p, rescale hc g p = rescale hc g 0 + L p) : rate g = rate (rescale hc g) := by
  have key : ∀ p, g p = stretch c⁻¹ (rescale hc g (stretch c p)) := by
    intro p; rw [rescale_apply, inv_stretch hc, inv_stretch hc]
  have hd : ∀ p q, rescale hc g q - rescale hc g p = L (q - p) := by
    intro p q; rw [hL q, hL p, map_sub]; abel
  have e1 : rate g = c⁻¹ * (c * (L ((0 : E), (1 : ℝ))).2) := by
    rw [rate, key, key 0, ← map_sub, hd, ← map_sub, sub_zero, stretch_time, map_smul,
      stretch_apply]
    rfl
  have e2 : rate (rescale hc g) = (L ((0 : E), (1 : ℝ))).2 := by
    rw [rate, hd, sub_zero]
  rw [e1, e2, inv_mul_cancel_left₀ hc]

/-- **Every change of frame is a Poincaré map, for any top speed.** Let space have at least two
(finitely many) dimensions, let `c ≠ 0`, and let `g` be a bijection of spacetime such that `g`
and its inverse keep the order for speed `c`, and the two clock rates agree. Then
`g p = g 0 + Λ p` with `Λ` linear, keeping `‖x‖² - c² t²` (in the form of the product `minkC c`)
and the direction of time. The proof rescales time to speed 1 (`causalAuto_rescale`) and applies
`affine_of_causal` and `poincare_of_causal`; once the maps are known to be affine, the
rescaling does not change the clock rates (`rate_rescale`). -/
theorem poincare_of_speed (hE : 2 ≤ finrank ℝ E) {c : ℝ} (hc : c ≠ 0) {g : E × ℝ ≃ E × ℝ}
    (h1 : ∀ p q, BeforeC c p q → BeforeC c (g p) (g q))
    (h2 : ∀ p q, BeforeC c p q → BeforeC c (g.symm p) (g.symm q))
    (hr : rate g = rate g.symm) :
    ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (Λ v) (Λ w) = minkC c v w) ∧
      0 < (Λ ((0 : E), (1 : ℝ))).2 ∧ ∀ p, g p = g 0 + Λ p := by
  set f := rescale hc g with hf_def
  have hf : CausalAuto f := causalAuto_rescale hc h1 h2
  obtain ⟨L, hL⟩ := affine_of_causal hE hf
  obtain ⟨L', hL'⟩ := affine_of_causal hE (causalAuto_rescale (g := g.symm) hc h2 h1)
  have hrf : ClockReciprocity f := by
    calc rate f = rate g := (rate_rescale hc g hL).symm
      _ = rate g.symm := hr
      _ = rate (rescale hc g.symm) := rate_rescale hc g.symm hL'
      _ = rate f.symm := rfl
  obtain ⟨Λ, hΛ, ht, hfΛ⟩ := poincare_of_causal hE hf hrf
  have key : ∀ p, g p = stretch c⁻¹ (f (stretch c p)) := by
    intro p; rw [hf_def, rescale_apply, inv_stretch hc, inv_stretch hc]
  refine ⟨(stretch c⁻¹).comp (Λ.comp (stretch c)), fun v w => ?_, ?_, fun p => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, minkC_eq, stretch_inv hc, hΛ]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [stretch_time, map_smul, stretch_apply]
    simp only [Prod.smul_snd, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hc]
    exact ht
  · rw [key p, hfΛ (stretch c p), key 0, map_zero (stretch c), map_add]
    rfl

section General

variable {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))}

/-- **Closure under inverses turns one-way influence into the two-way order.** For a member `g`
of a group that meets `Relativity c`, the inverse is a member too, so `g` keeps the order for
speed `c` both ways; after the time stretch, `g` keeps the order for speed 1 both ways. -/
theorem Relativity.causalAuto (h : Relativity c G) {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) :
    CausalAuto (rescale h.speed.ne' g) :=
  causalAuto_rescale h.speed.ne' (h.influence g hg) (h.influence g⁻¹ (G.inv_mem hg))

/-- **S1, S2 and clock-rate reciprocity for a group: every change of frame is a Poincaré map,
for any top speed.** When
space has at least two (finitely many) dimensions and the group `G` meets `Relativity c`,
every member `g` is `p ↦ g 0 + Λ p` with `Λ` linear, keeping `‖x‖² - c² t²` (as the product
`minkC c`) and the direction of time. This is `poincare_of_speed` for `g`, whose inverse is a
member too. -/
theorem poincare_of_relativity (hE : 2 ≤ finrank ℝ E) (h : Relativity c G)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) :
    ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (Λ v) (Λ w) = minkC c v w) ∧
      0 < (Λ ((0 : E), (1 : ℝ))).2 ∧ ∀ p, g p = g 0 + Λ p :=
  poincare_of_speed hE h.speed.ne' (h.influence g hg) (h.influence g⁻¹ (G.inv_mem hg))
    (h.reciprocity g hg)

end General

/-! ## Three space dimensions -/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinates `(t, x, y, z)` of an event, in the order used in `Wigner`. -/
noncomputable def toCoords : (E3 × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.2, p.1 0, p.1 1, p.1 2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

/-- The event with coordinates `(t, x, y, z)`. -/
noncomputable def ofCoords : (Fin 4 → ℝ) →ₗ[ℝ] (E3 × ℝ) where
  toFun q := (WithLp.toLp 2 ![q 1, q 2, q 3], q 0)
  map_add' p q := by ext i <;> try fin_cases i
                     all_goals simp
  map_smul' r p := by ext i <;> try fin_cases i
                      all_goals simp

/-- Reading off the coordinates of the event with given coordinates. -/
theorem toCoords_ofCoords (q : Fin 4 → ℝ) : toCoords (ofCoords q) = q := by
  ext i; fin_cases i <;> simp [toCoords, ofCoords]

/-- An event is known by its coordinates. -/
theorem ofCoords_toCoords (p : E3 × ℝ) : ofCoords (toCoords p) = p := by
  ext i <;> try fin_cases i
  all_goals simp [toCoords, ofCoords]

/-- The time coordinate. -/
theorem toCoords_zero (p : E3 × ℝ) : toCoords p 0 = p.2 := rfl

/-- The interval of `Wigner` is the Minkowski product of a vector with itself. -/
theorem interval_toCoords (v : E3 × ℝ) : Wigner.interval (toCoords v) = mink v v := by
  simp [Wigner.interval, toCoords, mink, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ring

/-- **Polarization.** A 4×4 matrix that keeps the interval of every vector is a change of
frame in the sense of `Wigner.IsFrame`. -/
theorem isFrame_of_interval (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ p, Wigner.interval (M *ᵥ p) = Wigner.interval p) : Wigner.IsFrame M := by
  have pol : ∀ p q : Fin 4 → ℝ,
      Wigner.interval (p + q) - Wigner.interval p - Wigner.interval q =
        2 * (-(p 0 * q 0) + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) := by
    intro p q; simp only [Wigner.interval, Pi.add_apply]; ring
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  have e := pol (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1)
  rw [← Matrix.mulVec_add, h, h, h, pol] at e
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at e
  have e' : -(M 0 i * M 0 j) + M 1 i * M 1 j + M 2 i * M 2 j + M 3 i * M 3 j =
      -((Pi.single i 1 : Fin 4 → ℝ) 0 * (Pi.single j 1 : Fin 4 → ℝ) 0) +
      (Pi.single i 1 : Fin 4 → ℝ) 1 * (Pi.single j 1 : Fin 4 → ℝ) 1 +
      (Pi.single i 1 : Fin 4 → ℝ) 2 * (Pi.single j 1 : Fin 4 → ℝ) 2 +
      (Pi.single i 1 : Fin 4 → ℝ) 3 * (Pi.single j 1 : Fin 4 → ℝ) 3 := by linarith
  rw [e']
  fin_cases i <;> fin_cases j <;> simp [Gauge.metric]

/-- **Every change of frame is a Poincaré map, in 3+1 dimensions, in coordinates.** For
three-dimensional Euclidean space and a group `G` that meets `Relativity c`, every member `g`
has, in the coordinates `(c t, x, y, z)`, the form `p ↦ g 0 + M p` with `M` a matrix in
`Wigner.timeKeeping`: it keeps the interval `-(c t)² + x² + y² + z²` and the direction of
time. The matrix is that of `Λ` from `poincare_of_relativity`; it keeps the interval of every
vector, so it is a Lorentz matrix by `isFrame_of_interval`. -/
theorem poincare_3d {c : ℝ} {G : Subgroup (Equiv.Perm (E3 × ℝ))} (h : Relativity c G)
    {g : Equiv.Perm (E3 × ℝ)} (hg : g ∈ G) :
    ∃ M : Wigner.timeKeeping, ∀ p, toCoords (stretch c (g p)) =
      toCoords (stretch c (g 0)) + Wigner.toMatrix M *ᵥ toCoords (stretch c p) := by
  have hc : c ≠ 0 := h.speed.ne'
  obtain ⟨Λ, hΛ, ht, hgΛ⟩ := poincare_of_relativity (by simp) h hg
  set Φ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := toCoords ∘ₗ
    ((stretch c : (E3 × ℝ) →L[ℝ] (E3 × ℝ)) : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ
    ((Λ : (E3 × ℝ) →L[ℝ] (E3 × ℝ)) : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ
    ((stretch c⁻¹ : (E3 × ℝ) →L[ℝ] (E3 × ℝ)) : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ ofCoords with hΦ_def
  have hΦ : ∀ q, Φ q = toCoords (stretch c (Λ (stretch c⁻¹ (ofCoords q)))) := fun q => rfl
  set M := LinearMap.toMatrix' Φ with hM_def
  have hM : ∀ q, M *ᵥ q = Φ q := LinearMap.toMatrix'_mulVec Φ
  have hframe : Wigner.IsFrame M := isFrame_of_interval M (fun q => by
    rw [hM, hΦ, interval_toCoords, ← minkC_eq, hΛ, minkC_eq, stretch_inv hc,
      ← interval_toCoords, toCoords_ofCoords])
  have htime : 0 < M 0 0 := by
    have e0 : ofCoords (Pi.single 0 1) = ((0 : E3), (1 : ℝ)) := by
      ext i <;> try fin_cases i
      all_goals simp [ofCoords]
    rw [hM_def, LinearMap.toMatrix'_apply, hΦ, e0, toCoords_zero, stretch_apply,
      show (stretch c⁻¹ ((0 : E3), (1 : ℝ))) = c⁻¹ • ((0 : E3), (1 : ℝ)) from stretch_time _,
      map_smul]
    simp only [Prod.smul_snd, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hc]
    exact ht
  refine ⟨Wigner.mkFrame M hframe htime, fun p => ?_⟩
  rw [Wigner.toMatrix_mkFrame, hM, hΦ, ofCoords_toCoords, inv_stretch hc, hgΛ p, map_add,
    map_add]

/-! ## The Poincaré group in 3+1 dimensions -/

/-- The linear map of spacetime whose matrix in the coordinates `(c t, x, y, z)` is `M`. -/
noncomputable def lorentzPart (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ) :=
  ((stretch c⁻¹ : (E3 × ℝ) →L[ℝ] (E3 × ℝ)) : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ)) ∘ₗ ofCoords ∘ₗ
    M.mulVecLin ∘ₗ toCoords ∘ₗ ((stretch c : (E3 × ℝ) →L[ℝ] (E3 × ℝ)) : (E3 × ℝ) →ₗ[ℝ] (E3 × ℝ))

/-- The linear part applied to an event. -/
theorem lorentzPart_apply (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (p : E3 × ℝ) :
    lorentzPart c M p = stretch c⁻¹ (ofCoords (M *ᵥ toCoords (stretch c p))) := rfl

/-- Two linear parts in a row. -/
theorem lorentzPart_mul {c : ℝ} (hc : c ≠ 0) (M N : Matrix (Fin 4) (Fin 4) ℝ) (p : E3 × ℝ) :
    lorentzPart c M (lorentzPart c N p) = lorentzPart c (M * N) p := by
  simp only [lorentzPart_apply, stretch_inv hc, toCoords_ofCoords, Matrix.mulVec_mulVec]

/-- The unit matrix gives the identity. -/
theorem lorentzPart_one {c : ℝ} (hc : c ≠ 0) (p : E3 × ℝ) : lorentzPart c 1 p = p := by
  simp only [lorentzPart_apply, Matrix.one_mulVec, ofCoords_toCoords, inv_stretch hc]

/-- The time part of the image of the unit time vector is the time-time entry. -/
theorem lorentzPart_time {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (lorentzPart c M ((0 : E3), (1 : ℝ))).2 = M 0 0 := by
  rw [lorentzPart_apply, stretch_apply, stretch_apply]
  simp only [ofCoords, LinearMap.coe_mk, AddHom.coe_mk, Wigner.mulVec_apply4, toCoords]
  simp
  field_simp

/-- **A Poincaré map** in 3+1 dimensions for top speed `c`: `p ↦ Λ p + a`, where the matrix of
`Λ` in the coordinates `(c t, x, y, z)` keeps the interval and the direction of time. -/
noncomputable def poincareMap {c : ℝ} (hc : c ≠ 0) (M : Wigner.timeKeeping) (a : E3 × ℝ) :
    Equiv.Perm (E3 × ℝ) where
  toFun p := lorentzPart c (Wigner.toMatrix M) p + a
  invFun q := lorentzPart c (Wigner.toMatrix M⁻¹) (q - a)
  left_inv p := by
    simp only [add_sub_cancel_right, lorentzPart_mul hc, ← Wigner.toMatrix_mul, inv_mul_cancel,
      Wigner.toMatrix_one, lorentzPart_one hc]
  right_inv q := by
    simp only [lorentzPart_mul hc, ← Wigner.toMatrix_mul, mul_inv_cancel, Wigner.toMatrix_one,
      lorentzPart_one hc, sub_add_cancel]

/-- A Poincaré map applied to an event. -/
theorem poincareMap_apply {c : ℝ} (hc : c ≠ 0) (M : Wigner.timeKeeping) (a p : E3 × ℝ) :
    poincareMap hc M a p = lorentzPart c (Wigner.toMatrix M) p + a := rfl

/-- Two Poincaré maps in a row. -/
theorem poincareMap_mul {c : ℝ} (hc : c ≠ 0) (M N : Wigner.timeKeeping) (a b : E3 × ℝ) :
    poincareMap hc M a * poincareMap hc N b =
      poincareMap hc (M * N) (lorentzPart c (Wigner.toMatrix M) b + a) := by
  ext1 p
  rw [Equiv.Perm.mul_apply, poincareMap_apply, poincareMap_apply, poincareMap_apply, map_add,
    lorentzPart_mul hc, Wigner.toMatrix_mul, add_assoc]

/-- The identity is a Poincaré map. -/
theorem poincareMap_one {c : ℝ} (hc : c ≠ 0) : poincareMap hc 1 0 = 1 := by
  ext1 p
  rw [poincareMap_apply, Wigner.toMatrix_one, lorentzPart_one hc, add_zero]; rfl

/-- The inverse of a Poincaré map. -/
theorem poincareMap_inv {c : ℝ} (hc : c ≠ 0) (M : Wigner.timeKeeping) (a : E3 × ℝ) :
    (poincareMap hc M a)⁻¹ =
      poincareMap hc M⁻¹ (-(lorentzPart c (Wigner.toMatrix M⁻¹) a)) := by
  ext1 p
  rw [poincareMap_apply, ← sub_eq_add_neg, ← map_sub]
  rfl

/-- **The Poincaré group** for top speed `c`, in 3+1 dimensions: the maps `p ↦ Λ p + a` whose
linear part has, in the coordinates `(c t, x, y, z)`, a matrix in `Wigner.timeKeeping`. It
contains boosts (`poincare_relativity`) and the reflection of space through the origin
(`reflection_mem_poincareGroup`). -/
noncomputable def poincareGroup {c : ℝ} (hc : c ≠ 0) : Subgroup (Equiv.Perm (E3 × ℝ)) where
  carrier := {g | ∃ M a, g = poincareMap hc M a}
  mul_mem' := by
    rintro _ _ ⟨M, a, rfl⟩ ⟨N, b, rfl⟩
    exact ⟨_, _, poincareMap_mul hc M N a b⟩
  one_mem' := ⟨1, 0, (poincareMap_one hc).symm⟩
  inv_mem' := by
    rintro _ ⟨M, a, rfl⟩
    exact ⟨_, _, poincareMap_inv hc M a⟩

/-- The clock rate of a Poincaré map is the time-time entry of its matrix. -/
theorem rate_poincareMap {c : ℝ} (hc : c ≠ 0) (M : Wigner.timeKeeping) (a : E3 × ℝ) :
    rate (poincareMap hc M a) = Wigner.toMatrix M 0 0 := by
  rw [rate, poincareMap_apply, poincareMap_apply, add_sub_add_right_eq_sub, ← map_sub, sub_zero,
    lorentzPart_time hc]

/-- The order for speed `c` in the coordinates `(c t, x, y, z)`. -/
theorem beforeC_iff_coords (c : ℝ) (p q : E3 × ℝ) :
    BeforeC c p q ↔ Wigner.interval (toCoords (stretch c (q - p))) < 0 ∧
      0 < toCoords (stretch c (q - p)) 0 := by
  rw [beforeC_iff, before_iff, ← map_sub, interval_toCoords, toCoords_zero]

/-- **Witness: the Poincaré group meets `Relativity c`.** For every top speed `c > 0`, the
Poincaré group for `c` meets `Relativity c`: a Lorentz matrix that keeps the direction of time
keeps the inside of the future light cone (`Wigner.IsFrame.forward`), and the matrix and its
inverse have the same time-time entry, which is the clock rate. -/
theorem relativity_poincareGroup {c : ℝ} (hc : 0 < c) : Relativity c (poincareGroup hc.ne') where
  speed := hc
  influence := by
    rintro _ ⟨M, a, rfl⟩ p q hpq
    have hM := Wigner.isFrame_toMatrix M
    have hd : stretch c (poincareMap hc.ne' M a q - poincareMap hc.ne' M a p) =
        ofCoords (Wigner.toMatrix M *ᵥ toCoords (stretch c (q - p))) := by
      rw [poincareMap_apply, poincareMap_apply, add_sub_add_right_eq_sub, ← map_sub,
        lorentzPart_apply, stretch_inv hc.ne']
    rw [beforeC_iff_coords] at hpq ⊢
    rw [hd, toCoords_ofCoords, hM.interval_mulVec]
    exact ⟨hpq.1, hM.forward (Wigner.toMatrix_time M) _ hpq.1.le hpq.2⟩
  reciprocity := by
    rintro _ ⟨M, a, rfl⟩
    rw [poincareMap_inv, rate_poincareMap, rate_poincareMap, Wigner.toMatrix_inv,
      (Wigner.isFrame_toMatrix M).inv_eq, Wigner.frameInv_zero_zero]

/-- **In 3+1 dimensions every group that meets S1, S2 and clock-rate reciprocity
(`Relativity c`) lies in the Poincaré group.** This is `poincare_3d` with the translation `g 0`. -/
theorem le_poincareGroup {c : ℝ} {G : Subgroup (Equiv.Perm (E3 × ℝ))} (h : Relativity c G) :
    G ≤ poincareGroup h.speed.ne' := by
  intro g hg
  obtain ⟨M, hM⟩ := poincare_3d h hg
  refine ⟨M, g 0, Equiv.ext fun p => ?_⟩
  have e : Wigner.toMatrix M *ᵥ toCoords (stretch c p) = toCoords (stretch c (g p - g 0)) := by
    rw [map_sub, map_sub, hM p]; abel
  rw [poincareMap_apply, lorentzPart_apply, e, ofCoords_toCoords, inv_stretch h.speed.ne',
    sub_add_cancel]

/-- **S1, S2 and clock-rate reciprocity in 3+1 dimensions, both ways.** For a top speed
`c > 0`, a group of bijections of spacetime meets `Relativity c` exactly when it is a subgroup
of the Poincaré group for `c`. So the Poincaré group is the largest group of changes of frame
that the readings of S1 and S2 used here, with clock-rate reciprocity, allow. -/
theorem relativity_iff {c : ℝ} (hc : 0 < c) (G : Subgroup (Equiv.Perm (E3 × ℝ))) :
    Relativity c G ↔ G ≤ poincareGroup hc.ne' :=
  ⟨le_poincareGroup, fun hG => ⟨hc, fun g hg => (relativity_poincareGroup hc).influence g (hG hg),
    fun g hg => (relativity_poincareGroup hc).reciprocity g (hG hg)⟩⟩

/-- The boost at speed 3/5 of the top speed along the x axis, as a matrix in the coordinates
`(c t, x, y, z)`. -/
noncomputable def boostMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5 / 4, 3 / 4, 0, 0; 3 / 4, 5 / 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The boost matrix is a change of frame. -/
theorem isFrame_boostMatrix : Wigner.IsFrame boostMatrix := by
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [boostMatrix, Gauge.metric] <;> norm_num

/-- **Witness: Minkowski space with the Poincaré group.** For three-dimensional Euclidean space
the dimension condition holds, the Poincaré group for `c` meets `Relativity c`, and it contains
a boost that fixes the origin and sends the event one time unit later at the origin to
`((3c/4) e₁, 5/4)`: the new frame finds the old clock moving at speed `3c/5` and ticking slower
by the factor `5/4`. -/
theorem poincare_relativity {c : ℝ} (hc : 0 < c) :
    2 ≤ finrank ℝ E3 ∧ Relativity c (poincareGroup hc.ne') ∧
      ∃ g ∈ poincareGroup hc.ne', g 0 = 0 ∧
        g ((0 : E3), (1 : ℝ)) = ((3 * c / 4) • EuclideanSpace.single 0 1, 5 / 4) := by
  refine ⟨by simp, relativity_poincareGroup hc,
    poincareMap hc.ne'
      (Wigner.mkFrame boostMatrix isFrame_boostMatrix (by norm_num [boostMatrix])) 0,
    ⟨_, _, rfl⟩, ?_, ?_⟩
  · rw [poincareMap_apply, map_zero, add_zero]
  · rw [poincareMap_apply, add_zero, Wigner.toMatrix_mkFrame, lorentzPart_apply]
    ext i <;> try fin_cases i
    all_goals simp [stretch_apply, ofCoords, toCoords, boostMatrix]
    all_goals field_simp

/-- The reflection of space through the origin, as a matrix in the coordinates
`(c t, x, y, z)`. -/
noncomputable def reflectMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- The reflection matrix is a change of frame. -/
theorem isFrame_reflectMatrix : Wigner.IsFrame reflectMatrix := by
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [reflectMatrix, Gauge.metric]

/-- The reflection matrix has determinant `-1`: it reverses the orientation of space. -/
theorem det_reflectMatrix : reflectMatrix.det = -1 := by
  rw [reflectMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [Matrix.cons_val]

/-- **The orientation of space is not fixed.** For every top speed `c > 0`, the Poincaré group
for `c`, which meets `Relativity c` (`relativity_poincareGroup`), contains the reflection
`(x, t) ↦ (-x, t)`, whose matrix in the coordinates `(c t, x, y, z)` has determinant `-1`. So
S1, S2 and clock-rate reciprocity, read as here, do not single out an orientation of space. -/
theorem reflection_mem_poincareGroup {c : ℝ} (hc : 0 < c) :
    ∃ g ∈ poincareGroup hc.ne', (∀ p : E3 × ℝ, g p = (-p.1, p.2)) ∧
      ∃ M : Wigner.timeKeeping, (Wigner.toMatrix M).det = -1 ∧ g = poincareMap hc.ne' M 0 := by
  let M := Wigner.mkFrame reflectMatrix isFrame_reflectMatrix (by simp [reflectMatrix])
  refine ⟨poincareMap hc.ne' M 0, ⟨_, _, rfl⟩, fun p => ?_, M, ?_, rfl⟩
  · rw [poincareMap_apply, add_zero, Wigner.toMatrix_mkFrame, lorentzPart_apply]
    ext i <;> try fin_cases i
    all_goals simp [stretch_apply, ofCoords, toCoords, reflectMatrix, Matrix.mulVec_diagonal,
      inv_mul_cancel_left₀ hc.ne']
  · rw [Wigner.toMatrix_mkFrame, det_reflectMatrix]

/-! ## Counterexamples -/

/-- The Galilean boost at velocity `u` along `e`: `(x, t) ↦ (x + u t e, t)`. -/
noncomputable def galilean (u : ℝ) (e : E) : Equiv.Perm (E × ℝ) where
  toFun p := (p.1 + (u * p.2) • e, p.2)
  invFun p := (p.1 - (u * p.2) • e, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- **Counterexample: a Galilean boost breaks S2.** For a top speed `c > 0`, a unit vector `e`
and a velocity `u ≠ 0`, the Galilean boost `(x, t) ↦ (x + u t e, t)` and its inverse keep clock
rates (both are 1), but the boost moves some event inside the light cone of the origin to an
event outside it. So no group that contains it meets `Relativity c`: the Galilean branch that
linear derivations of the Lorentz transformation leave open is excluded by S2 directly. -/
theorem galilean_not_relativity {c : ℝ} (hc : 0 < c) {e : E} (he : ‖e‖ = 1) {u : ℝ}
    (hu : u ≠ 0) :
    rate (galilean u e) = 1 ∧ rate ⇑(galilean u e)⁻¹ = 1 ∧
      (∃ p q, BeforeC c p q ∧ ¬ BeforeC c (galilean u e p) (galilean u e q)) ∧
      ∀ G : Subgroup (Equiv.Perm (E × ℝ)), galilean u e ∈ G → ¬ Relativity c G := by
  have bad : ∃ p q, BeforeC c p q ∧ ¬ BeforeC c (galilean u e p) (galilean u e q) := by
    have key : ∃ τ : ℝ, |τ| < c ∧ c ≤ |τ + u| := by
      rcases hu.lt_or_gt with hu | hu
      · refine ⟨-max (c + u) 0, ?_, ?_⟩
        · rw [abs_neg, abs_of_nonneg (le_max_right _ _)]
          exact max_lt (by linarith) hc
        · have := le_max_left (c + u) 0
          have := neg_le_abs (-max (c + u) 0 + u)
          linarith
      · refine ⟨max (c - u) 0, ?_, ?_⟩
        · rw [abs_of_nonneg (le_max_right _ _)]
          exact max_lt (by linarith) hc
        · have := le_max_left (c - u) 0
          have := le_abs_self (max (c - u) 0 + u)
          linarith
    obtain ⟨τ, h1, h2⟩ := key
    refine ⟨0, (τ • e, 1), ?_, ?_⟩
    · simp only [BeforeC, sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one]
      exact h1
    · have e0 : galilean u e 0 = 0 := by
        show ((0 : E) + (u * 0) • e, (0 : ℝ)) = 0
        simp
      have e1 : galilean u e (τ • e, 1) = ((τ + u) • e, 1) := by
        show (τ • e + (u * 1) • e, (1 : ℝ)) = _
        rw [mul_one, ← add_smul]
      rw [e0, e1]
      simp only [BeforeC, sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one, not_lt]
      exact h2
  refine ⟨?_, ?_, bad, fun G hG h => ?_⟩
  · show ((0 : E) + (u * 1) • e - ((0 : E) + (u * 0) • e), (1 : ℝ) - 0).2 = 1
    simp
  · show ((0 : E) - (u * 1) • e - ((0 : E) - (u * 0) • e), (1 : ℝ) - 0).2 = 1
    simp
  · obtain ⟨p, q, hpq, hn⟩ := bad
    exact hn (h.influence _ hG p q hpq)

/-- Shrinking space by half: `(x, t) ↦ (x / 2, t)`. -/
noncomputable def halfSpace : Equiv.Perm (E × ℝ) where
  toFun p := ((1 / 2 : ℝ) • p.1, p.2)
  invFun p := ((2 : ℝ) • p.1, p.2)
  left_inv p := by ext <;> simp [smul_smul]
  right_inv p := by ext <;> simp [smul_smul]

/-- **Counterexample: closure under inverses is needed.** Shrinking space by half keeps the
order for speed `c` one way and keeps clock rates (both are 1), but it is not a Poincaré map,
and its inverse, which doubles space, breaks the order. So a set of maps that each keep the
order one way need not consist of Poincaré maps; the group reading of S1, which puts the
inverse in the set, is what rules this out. -/
theorem one_way_example {c : ℝ} (hc : 0 < c) {e : E} (he : ‖e‖ = 1) :
    (∀ p q : E × ℝ, BeforeC c p q → BeforeC c (halfSpace p) (halfSpace q)) ∧
      rate (halfSpace : Equiv.Perm (E × ℝ)) = 1 ∧
      rate ⇑(halfSpace⁻¹ : Equiv.Perm (E × ℝ)) = 1 ∧
      (∃ p q : E × ℝ, BeforeC c p q ∧ ¬ BeforeC c (halfSpace⁻¹ p) (halfSpace⁻¹ q)) ∧
      (¬ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (Λ v) (Λ w) = minkC c v w) ∧
        ∀ p, halfSpace p = halfSpace 0 + Λ p) ∧
      ∀ G : Subgroup (Equiv.Perm (E × ℝ)), halfSpace ∈ G → ¬ Relativity c G := by
  have hh : ∀ p : E × ℝ, halfSpace p = ((1 / 2 : ℝ) • p.1, p.2) := fun p => rfl
  have hi : ∀ p : E × ℝ, (halfSpace⁻¹ : Equiv.Perm (E × ℝ)) p = ((2 : ℝ) • p.1, p.2) :=
    fun p => rfl
  have bad : ∃ p q : E × ℝ, BeforeC c p q ∧ ¬ BeforeC c (halfSpace⁻¹ p) (halfSpace⁻¹ q) := by
    refine ⟨0, ((3 * c / 4) • e, 1), ?_, ?_⟩
    · simp only [BeforeC, sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one]
      rw [abs_of_pos (by positivity)]
      linarith
    · rw [hi, hi]
      simp only [BeforeC, Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_sub_mk, sub_zero,
        smul_smul, norm_smul, Real.norm_eq_abs, he, mul_one, not_lt]
      rw [abs_of_pos (by positivity)]
      linarith
  refine ⟨fun p q h => ?_, ?_, ?_, bad, ?_, fun G hG h => ?_⟩
  · rw [hh, hh]
    simp only [BeforeC, Prod.mk_sub_mk, ← smul_sub, norm_smul] at h ⊢
    have := norm_nonneg (q - p).1
    rw [Real.norm_of_nonneg (by norm_num)]
    simp only [Prod.fst_sub, Prod.snd_sub] at h this ⊢
    linarith
  · simp [rate, hh]
  · simp [rate, hi]
  · rintro ⟨Λ, hΛ, hfΛ⟩
    have h1 : Λ (e, 0) = ((1 / 2 : ℝ) • e, 0) := by
      have := hfΛ (e, 0)
      rw [hh, hh] at this
      simp only [Prod.fst_zero, Prod.snd_zero, smul_zero] at this
      rw [this, Prod.mk_zero_zero, zero_add]
    have := hΛ (e, 0) (e, 0)
    rw [h1, minkC_self, minkC_self] at this
    simp only [norm_smul, he] at this
    norm_num at this
  · obtain ⟨p, q, hpq, hn⟩ := bad
    exact hn (h.influence _ (G.inv_mem hG) p q hpq)

/-- The dilations `p ↦ r • p` with `r > 0`, as a group of bijections of spacetime. -/
noncomputable def dilationGroup : Subgroup (Equiv.Perm (E × ℝ)) where
  carrier := {g | ∃ r : ℝ, 0 < r ∧ ∀ p, g p = r • p}
  mul_mem' := by
    rintro g h ⟨r, hr, hg⟩ ⟨s, hs, hh⟩
    exact ⟨r * s, mul_pos hr hs, fun p => by rw [Equiv.Perm.mul_apply, hh, hg, smul_smul]⟩
  one_mem' := ⟨1, one_pos, fun p => by rw [one_smul]; rfl⟩
  inv_mem' := by
    rintro g ⟨r, hr, hg⟩
    exact ⟨r⁻¹, inv_pos.mpr hr, fun p => by
      rw [Equiv.Perm.inv_eq_iff_eq, hg, smul_inv_smul₀ hr.ne']⟩

/-- Doubling every coordinate, as a bijection. -/
noncomputable def doubling : Equiv.Perm (E × ℝ) where
  toFun p := (2 : ℝ) • p
  invFun p := (2 : ℝ)⁻¹ • p
  left_inv p := inv_smul_smul₀ two_ne_zero p
  right_inv p := smul_inv_smul₀ two_ne_zero p

/-- **Counterexample: clock-rate reciprocity is needed.** The dilations form a group whose
members keep the order for every speed `c`, but doubling every coordinate has clock rate 2 and
its inverse has clock rate 1/2. So the group does not meet `Relativity c`, and for `c ≠ 0`
doubling is not a Poincaré map for the speed `c`. -/
theorem dilation_not_relativity {c : ℝ} :
    (∀ g ∈ (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))), ∀ p q,
      BeforeC c p q → BeforeC c (g p) (g q)) ∧
      doubling ∈ (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) ∧
      rate (doubling : Equiv.Perm (E × ℝ)) = 2 ∧
      rate ⇑(doubling⁻¹ : Equiv.Perm (E × ℝ)) = 1 / 2 ∧
      ¬ Relativity c (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) ∧
      (c ≠ 0 → ¬ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (Λ v) (Λ w) = minkC c v w) ∧
        ∀ p, (doubling : Equiv.Perm (E × ℝ)) p = doubling 0 + Λ p) := by
  have r1 : rate (doubling : Equiv.Perm (E × ℝ)) = 2 := by
    show ((2 : ℝ) • ((0 : E), (1 : ℝ)) - (2 : ℝ) • 0).2 = 2
    simp
  have r2 : rate ⇑(doubling⁻¹ : Equiv.Perm (E × ℝ)) = 1 / 2 := by
    show ((2 : ℝ)⁻¹ • ((0 : E), (1 : ℝ)) - (2 : ℝ)⁻¹ • 0).2 = 1 / 2
    simp
  have hd : doubling ∈ (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) :=
    ⟨2, two_pos, fun p => rfl⟩
  refine ⟨?_, hd, r1, r2, fun h => ?_, fun hc => ?_⟩
  · rintro g ⟨r, hr, hg⟩ p q hpq
    rw [BeforeC, hg, hg, ← smul_sub, Prod.smul_fst, Prod.smul_snd, norm_smul,
      Real.norm_of_nonneg hr.le, smul_eq_mul]
    rw [BeforeC] at hpq
    nlinarith
  · have := h.reciprocity _ hd
    rw [r1, r2] at this
    norm_num at this
  · rintro ⟨Λ, hΛ, hfΛ⟩
    have h1 : Λ ((0 : E), (1 : ℝ)) = ((0 : E), (2 : ℝ)) := by
      have := hfΛ ((0 : E), (1 : ℝ))
      have e1 : (doubling : Equiv.Perm (E × ℝ)) ((0 : E), (1 : ℝ)) = ((0 : E), (2 : ℝ)) := by
        show (2 : ℝ) • ((0 : E), (1 : ℝ)) = _
        ext <;> simp
      have e0 : (doubling : Equiv.Perm (E × ℝ)) 0 = 0 := by
        show (2 : ℝ) • (0 : E × ℝ) = 0
        simp
      rw [e1, e0, zero_add] at this
      exact this.symm
    have := hΛ ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ))
    rw [h1, minkC_self, minkC_self] at this
    simp only [norm_zero] at this
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    apply hc2
    nlinarith

/-- The changes of frame that keep the order of S2 both ways and fix the origin and the event
one time unit later at the origin. -/
def fixingGroup : Subgroup (Equiv.Perm (E × ℝ)) where
  carrier := {g | CausalAuto g ∧ g 0 = 0 ∧ g ((0 : E), (1 : ℝ)) = ((0 : E), (1 : ℝ))}
  mul_mem' := by
    rintro g h ⟨hg, hg0, hg1⟩ ⟨hh, hh0, hh1⟩
    refine ⟨fun p q => (hh p q).trans (hg (h p) (h q)), ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hh0, hg0]
    · rw [Equiv.Perm.mul_apply, hh1, hg1]
  one_mem' := ⟨fun p q => Iff.rfl, rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨hg, hg0, hg1⟩
    refine ⟨fun p q => ?_, ?_, ?_⟩
    · have := hg (g⁻¹ p) (g⁻¹ q)
      rw [show ∀ x, g (g⁻¹ x) = x from g.apply_symm_apply,
        show ∀ x, g (g⁻¹ x) = x from g.apply_symm_apply] at this
      exact this.symm
    · rw [Equiv.Perm.inv_eq_iff_eq, hg0]
    · rw [Equiv.Perm.inv_eq_iff_eq, hg1]

omit [InnerProductSpace ℝ E] in
/-- The group `fixingGroup` meets `Relativity 1`: its members keep the order both ways, and
each member and its inverse fix the origin and the event one time unit later there, so both
clock rates are 1. -/
theorem relativity_fixingGroup : Relativity 1 (fixingGroup : Subgroup (Equiv.Perm (E × ℝ))) where
  speed := one_pos
  influence := by
    rintro g ⟨hg, -, -⟩ p q h
    rw [beforeC_one] at h ⊢
    exact (hg p q).mp h
  reciprocity := by
    intro g hg
    obtain ⟨-, hi0, hi1⟩ := fixingGroup.inv_mem hg
    obtain ⟨-, hg0, hg1⟩ := hg
    rw [rate, rate, hg0, hg1, hi0, hi1]

/-- **Counterexample: the dimension condition is needed.** In one space dimension the group
`fixingGroup` meets `Relativity 1` and contains Zeeman's map `planeMap` of `plane_example`,
which is not of the form `p ↦ planeMap 0 + Λ p` for any linear `Λ`. So the conclusion of
`poincare_of_relativity` fails when space has one dimension. -/
theorem plane_relativity :
    finrank ℝ ℝ = 1 ∧ Relativity 1 (fixingGroup : Subgroup (Equiv.Perm (ℝ × ℝ))) ∧
      planeMap ∈ (fixingGroup : Subgroup (Equiv.Perm (ℝ × ℝ))) ∧
      ¬ ∃ Λ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ∀ p, planeMap p = planeMap 0 + Λ p := by
  obtain ⟨h1, h2, _, h3⟩ := plane_example
  refine ⟨h1, relativity_fixingGroup, ⟨h2, ?_, ?_⟩, h3⟩
  · have := planeMap_time 0
    rw [zero_pow (by norm_num)] at this
    exact this
  · have := planeMap_time 1
    rw [one_pow] at this
    exact this

end FromAxioms.Causality

/-!
# The boosts along one direction meet the one-dimensional relativity principle

`Relativity.lean` works in one space dimension. Its relativity principle `Frames.Relativity`
reads two properties off S1 and adds three assumptions: isotropy (`A_neg`, `C_neg`, `D_neg`),
reciprocity (`inv`) and closure under composition (`comp`). This part derives all of them,
and the constant `K = 1 / c ^ 2` of `Relativity.one_parameter_family`, for the boosts along one
direction inside a group of changes of frame that meets `Causal c` (S1 and S2, read as in
`Relativity c` but without clock-rate reciprocity) when space has at least two dimensions.

A boost along the unit vector `e` (`IsBoostAlong`) fixes the event where the two origins meet,
keeps every place coordinate orthogonal to `e`, keeps the direction of `e`, and acts on the
place `s` along `e` and the time `t` as `s' = A (s - v t)`, `t' = C s + D t`: the origin of the
new frame moves at velocity `v` along `e`. This is the form of a change of frame in
`Relativity.lean`, so a family of such boosts is a `Frames` family.

Clock-rate reciprocity is not used here. Zeeman's theorem leaves a positive scale factor open
(`zeeman`), and the dilations meet `Causal c` (`causal_dilationGroup`). For a boost the scale is
fixed instead by the condition that it keeps every place coordinate orthogonal to `e`: lengths
across the motion are unchanged (`poincare_of_fixed`). This needs a nonzero place orthogonal to
`e`, which exists because space has at least two dimensions (`exists_orth_ne`).

* `boost_form_eq`: a member of the group of the form of a boost along `e`, whatever the sign of
  `A`, has `|v| < c`, `D = gam c v`, `C = -(v / c ^ 2) D` and `A ^ 2 = D ^ 2`.
* `boost_along_eq`: every boost along `e` in the group is Einstein's,
  `A = gam c v`, `C = -(v / c ^ 2) A`, `D = A`, with `|v| < c`.
* `frames_of_relativity`: a `Frames` family whose frames are boosts along `e` in the group, and
  which has a frame at every velocity at which the group has a boost along `e`, meets
  `Frames.Relativity`, with `C v = -(v / c ^ 2) A v`. The fields `neg_mem`, `A_neg`, `C_neg`,
  `D_neg`, `inv` and `comp` are proved, not assumed: `neg_mem` and `comp` come from the closure
  of the group under inverses and products, and the others from `boost_along_eq`. Only
  `exists_ne` is a hypothesis (`hmove`).
* `boostFrames c e G`: the family of all boosts along `e` in `G`, with Einstein's coefficients.
  `boostFrames_relativity`: it meets `Frames.Relativity` as soon as `G` has one boost along `e`
  at a velocity other than 0.
* Witnesses `frames_witness` and `boostFrames_poincareGroup`: in 3+1 dimensions the Poincaré
  group, the x axis and Einstein's family `Relativity.lorentz c` meet every hypothesis, and the
  boosts along the x axis in the Poincaré group are exactly Einstein's family.
* Counterexamples: `two_speeds_not_relativity` (a family that keeps only some of the velocities
  of the group's boosts is not closed under composition, so `hall` is needed),
  `bot_not_relativity` (the group with only the identity meets `Causal c` but has no moving
  boost, so `hmove` is needed), and `mirrorFrames_not_relativity` (without `0 < A` in the
  definition of a boost, the boosts followed by the mirror of the x axis meet the other
  hypotheses but not `Frames.Relativity`, so `0 < A` is needed).

What is not derived: that the group has a boost along `e` at a velocity other than 0 is the
hypothesis `hmove`. That a boost keeps the direction of `e` (`0 < A`) is part of the definition
of a boost along `e`; it is not derived from `Causal c` or from `Relativity c`, since the
Poincaré group contains the mirror `x ↦ -x` that keeps `y`, `z` and `t`, which meets every other
condition of a boost along the x axis, with `A = -1` (`mirror_mem_poincareGroup`). That a boost
keeps the places orthogonal to `e` is part of the definition too. Rotations, and boosts in other
directions, are covered by `poincare_of_relativity` and `poincare_3d` but are not put in the
one-dimensional language of `Relativity.lean`.
-/

namespace FromAxioms.Causality

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## S1 and S2 without clock-rate reciprocity -/

/-- **S1 and S2 for a group of changes of frame.** The fields `speed` and `influence` of
`Relativity c`, without clock-rate reciprocity: the changes of frame form a group `G` of
one-to-one maps of all events onto all events (S1), and each of them keeps the order for top
speed `c` (S2, read as in `Relativity c`, which also assumes that every speed below `c` is
possible in every direction). -/
structure Causal (c : ℝ) (G : Subgroup (Equiv.Perm (E × ℝ))) : Prop where
  /-- The top speed is positive. -/
  speed : 0 < c
  /-- S2, the same top speed in every frame. -/
  influence : ∀ g ∈ G, ∀ p q, BeforeC c p q → BeforeC c (g p) (g q)

omit [InnerProductSpace ℝ E] in
/-- A group that meets `Relativity c` meets `Causal c`. -/
theorem Relativity.toCausal {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))} (h : Relativity c G) :
    Causal c G :=
  ⟨h.speed, h.influence⟩

/-- **`Causal c` is weaker than `Relativity c`.** For every `c > 0` the group of the maps
`p ↦ r • p` with `r > 0` meets `Causal c` but not `Relativity c`
(`dilation_not_relativity`). -/
theorem causal_dilationGroup {c : ℝ} (hc : 0 < c) :
    Causal c (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) ∧
      ¬ Relativity c (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) :=
  ⟨⟨hc, (dilation_not_relativity (c := c)).1⟩, (dilation_not_relativity (c := c)).2.2.2.2.1⟩

/-- When space has at least two dimensions, every vector `e` has a nonzero vector orthogonal
to it. -/
theorem exists_orth_ne (hE : 2 ≤ finrank ℝ E) (e : E) : ∃ y : E, y ≠ 0 ∧ ⟪e, y⟫_ℝ = 0 := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hlt : finrank ℝ (ℝ ∙ e) < finrank ℝ E := by
    have := finrank_span_le_card (R := ℝ) ({e} : Set E); simp at this; omega
  have hne : (ℝ ∙ e) ≠ ⊤ := fun h => by rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.orthogonal_eq_bot_iff.not.mpr hne)
  refine ⟨y, hy0, ?_⟩
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e) hy

/-- **A map that fixes a place fixes the unit.** Let space have at least two (finitely many)
dimensions and `c ≠ 0`. A bijection `g` of spacetime such that `g` and its inverse keep the
order for speed `c`, which fixes the origin and one event `(y, 0)` with `y ≠ 0`, is
`p ↦ g 0 + Λ p` with `Λ` linear, keeping `‖x‖² - c² t²` (as the product `minkC c`) and the
direction of time. This is `poincare_of_speed` with the clock-rate reciprocity replaced by the
fixed place: in Zeeman's form `g = g 0 + √λ Λ` (after the time stretch), the fixed place gives
`‖y‖² = λ ‖y‖²`, so `λ = 1`. -/
theorem poincare_of_fixed (hE : 2 ≤ finrank ℝ E) {c : ℝ} (hc : c ≠ 0) {g : E × ℝ ≃ E × ℝ}
    (h1 : ∀ p q, BeforeC c p q → BeforeC c (g p) (g q))
    (h2 : ∀ p q, BeforeC c p q → BeforeC c (g.symm p) (g.symm q))
    (h0 : g 0 = 0) {y : E} (hy0 : y ≠ 0) (hy : g (y, 0) = (y, 0)) :
    ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (Λ v) (Λ w) = minkC c v w) ∧
      0 < (Λ ((0 : E), (1 : ℝ))).2 ∧ ∀ p, g p = g 0 + Λ p := by
  set f := rescale hc g with hf_def
  have hf : CausalAuto f := causalAuto_rescale hc h1 h2
  obtain ⟨lam, hlam, Λ, hΛ, ht, hfΛ⟩ := zeeman hE hf
  have hf0 : f 0 = 0 := by
    rw [hf_def, rescale_apply, map_zero, h0, map_zero]
  have hfy : f (y, 0) = (y, 0) := by
    rw [hf_def, rescale_apply,
      show stretch c⁻¹ ((y, 0) : E × ℝ) = (y, 0) by rw [stretch_apply, mul_zero], hy,
      stretch_apply, mul_zero]
  have e1 : Real.sqrt lam • Λ (y, 0) = (y, 0) := by
    have := hfΛ (y, 0); rw [hfy, hf0, zero_add] at this; exact this.symm
  have e2 := hΛ (y, 0) (y, 0)
  have e3 : mink ((y, 0) : E × ℝ) (y, 0) = lam * mink (Λ (y, 0)) (Λ (y, 0)) := by
    conv_lhs => rw [← e1]
    rw [mink_smul_left, mink_smul_right, ← mul_assoc, Real.mul_self_sqrt hlam.le]
  rw [e2] at e3
  have hm : mink ((y, 0) : E × ℝ) (y, 0) ≠ 0 := by
    rw [mink_self]; simp [hy0]
  have hl1 : lam = 1 := by
    have : (lam - 1) * mink ((y, 0) : E × ℝ) (y, 0) = 0 := by linear_combination -e3
    linarith [(mul_eq_zero.mp this).resolve_right hm]
  have hfL : ∀ p, f p = f 0 + Λ p := fun p => by rw [hfΛ p, hl1, Real.sqrt_one, one_smul]
  have key : ∀ p, g p = stretch c⁻¹ (f (stretch c p)) := by
    intro p; rw [hf_def, rescale_apply, inv_stretch hc, inv_stretch hc]
  refine ⟨(stretch c⁻¹).comp (Λ.comp (stretch c)), fun v w => ?_, ?_, fun p => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, minkC_eq, stretch_inv hc, hΛ]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [stretch_time, map_smul, stretch_apply]
    simp only [Prod.smul_snd, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hc]
    exact ht
  · rw [key p, hfL (stretch c p), key 0, map_zero (stretch c), map_add]
    rfl

/-! ## Boosts along one direction -/

/-- **The form of a boost along `e` at velocity `v`**, with coefficients `A`, `C`, `D` and no
condition on the sign of `A`. The map `g` sends the event with place `s • e + y`, where `y` is
orthogonal to `e`, and time `t` to the event with place `(A (s - v t)) • e + y` and time
`C s + D t`. -/
def IsBoostForm (e : E) (g : E × ℝ → E × ℝ) (v A C D : ℝ) : Prop :=
  ∀ (s t : ℝ) (y : E), ⟪e, y⟫_ℝ = 0 →
    g (s • e + y, t) = ((A * (s - v * t)) • e + y, C * s + D * t)

/-- **A boost along the unit vector `e` at velocity `v`**, with coefficients `A`, `C`, `D`. The
map `g` sends the event with place `s • e + y`, where `y` is orthogonal to `e`, and time `t` to
the event with place `(A (s - v t)) • e + y` and time `C s + D t`, and `0 < A`. So `g` fixes the
event where the two origins meet, keeps every place coordinate orthogonal to `e`, moves the
origin of the new frame at velocity `v` along `e` (the events `s = v t` get the new place 0), and
keeps the direction of `e`. On the line of `e` and time it is the change of frame of
`Relativity.Frames` with coefficients `A`, `C`, `D`. The second part is `IsBoostForm`. -/
def IsBoostAlong (e : E) (g : E × ℝ → E × ℝ) (v A C D : ℝ) : Prop :=
  0 < A ∧ ∀ (s t : ℝ) (y : E), ⟪e, y⟫_ℝ = 0 →
    g (s • e + y, t) = ((A * (s - v * t)) • e + y, C * s + D * t)

section Boosts

variable {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))}

/-- **A map of the form of a boost along one direction in the group is Einstein's, up to the
sign of `A`.** When space has at least two (finitely many) dimensions and the group `G` meets
`Causal c` (S1 and S2), a member of `G` of the form of a boost along the unit vector `e` at
velocity `v` (`IsBoostForm`) has `|v| < c`, `D = gam c v`, `C = -(v / c ^ 2) D` and
`A ^ 2 = D ^ 2`. The proof applies `poincare_of_fixed`, with a nonzero place orthogonal to `e`
as the fixed place, to the images of the unit vectors `(e, 0)` and `(0, 1)`: keeping
`‖x‖² - c² t²` gives three equations for `A`, `C`, `D`, and keeping the direction of time
picks the positive root for `D`. -/
theorem boost_form_eq (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E} (he : ‖e‖ = 1)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) {v A C D : ℝ} (hb : IsBoostForm e g v A C D) :
    v ∈ Set.Ioo (-c) c ∧ D = Relativity.gam c v ∧ C = -(v / c ^ 2) * D ∧ A ^ 2 = D ^ 2 := by
  have hc := h.speed
  have hg0 : g 0 = 0 := by
    rw [← Prod.mk_zero_zero]
    simpa using hb 0 0 0 (inner_zero_right _)
  obtain ⟨y, hy0, hy⟩ := exists_orth_ne hE e
  have hgy : g (y, 0) = (y, 0) := by simpa using hb 0 0 y hy
  obtain ⟨Λ, hΛ, ht, hgΛ⟩ := poincare_of_fixed hE hc.ne' (h.influence g hg)
    (h.influence g⁻¹ (G.inv_mem hg)) hg0 hy0 hgy
  have hL : ∀ p, Λ p = g p := fun p => by rw [hgΛ p, hg0, zero_add]
  have hx : Λ (e, 0) = (A • e, C) := by
    have := hb 1 0 0 (inner_zero_right _)
    rw [hL]
    simpa using this
  have hy1 : Λ (0, 1) = ((-(A * v)) • e, D) := by
    have := hb 0 1 0 (inner_zero_right _)
    rw [hL]
    simpa using this
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h1 := hΛ (e, 0) (e, 0)
  have h2 := hΛ (0, 1) (0, 1)
  have h3 := hΛ (e, 0) (0, 1)
  rw [hx] at h1 h3
  rw [hy1] at h2 h3
  simp only [minkC, real_inner_smul_left, real_inner_smul_right, hee,
    inner_zero_right] at h1 h2 h3
  rw [hy1] at ht
  simp only at ht
  -- the three equations in plain form
  have e1 : A ^ 2 - c ^ 2 * C ^ 2 = 1 := by linear_combination h1
  have e2 : v ^ 2 * A ^ 2 - c ^ 2 * D ^ 2 = -c ^ 2 := by linear_combination h2
  have e3 : -v * A ^ 2 - c ^ 2 * C * D = 0 := by linear_combination h3
  have hT : A ^ 2 * c ^ 2 - v ^ 2 * A ^ 2 - c ^ 2 = 0 := by
    linear_combination c ^ 2 * D ^ 2 * e1 - (-v * A ^ 2 + c ^ 2 * C * D) * e3
      + (A ^ 2 - 1) * e2
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have hAD : A ^ 2 = D ^ 2 := by
    have h4 : c ^ 2 * (A ^ 2 - D ^ 2) = 0 := by linear_combination e2 + hT
    linear_combination (mul_eq_zero.mp h4).resolve_left hc2
  have hC : C = -(v / c ^ 2) * D := by
    field_simp
    have h7 : D * (c ^ 2 * C + v * D) = 0 := by linear_combination -e3 - v * hAD
    linear_combination (mul_eq_zero.mp h7).resolve_left ht.ne'
  have hsq : D ^ 2 * (1 - v ^ 2 / c ^ 2) = 1 := by
    field_simp
    linear_combination hT + (v ^ 2 - c ^ 2) * hAD
  have hs : 0 < 1 - v ^ 2 / c ^ 2 := by
    by_contra hle
    nlinarith [sq_nonneg D]
  have hv : v ∈ Set.Ioo (-c) c := by
    have hlt : v ^ 2 < c ^ 2 := by
      have : v ^ 2 / c ^ 2 < 1 := by linarith
      rwa [div_lt_one (by positivity)] at this
    exact abs_lt.mp (abs_lt_of_sq_lt_sq hlt hc.le)
  refine ⟨hv, ?_, hC, hAD⟩
  have e : 1 - v ^ 2 / c ^ 2 = (1 / D) ^ 2 := by
    rw [div_pow, one_pow, eq_div_iff (pow_ne_zero 2 ht.ne')]
    linear_combination hsq
  rw [Relativity.gam, e, Real.sqrt_sq (by positivity), one_div_one_div]

/-- **Every boost along one direction in the group is Einstein's.** When space has at least two
(finitely many) dimensions and the group `G` meets `Causal c` (S1 and S2), a member of `G` that
is a boost along the unit vector `e` at velocity `v` has `|v| < c` and the coefficients of
`Relativity.lorentz c`: `A = gam c v`, `C = -(v / c ^ 2) A`, `D = A`. This is `boost_form_eq`
with `0 < A`. Clock-rate reciprocity is not used: the condition that a boost keeps every place
orthogonal to `e` fixes the unit. -/
theorem boost_along_eq (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E} (he : ‖e‖ = 1)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) {v A C D : ℝ} (hb : IsBoostAlong e g v A C D) :
    v ∈ Set.Ioo (-c) c ∧ A = Relativity.gam c v ∧ C = -(v / c ^ 2) * A ∧ D = A := by
  obtain ⟨hv, hD, hC, hAD⟩ := boost_form_eq hE h he hg hb.2
  have hDA : D = A := by
    have hDpos : 0 < D := by rw [hD]; exact Relativity.gam_pos h.speed hv
    nlinarith [hb.1]
  subst hDA
  exact ⟨hv, hD, hC, rfl⟩

/-- A boost along `e` in a group that meets `Causal c` written out with Einstein's
coefficients. -/
theorem boost_along_apply (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E} (he : ‖e‖ = 1)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) {v A C D : ℝ} (hb : IsBoostAlong e g v A C D)
    (s t : ℝ) (y : E) (hy : ⟪e, y⟫_ℝ = 0) :
    g (s • e + y, t) = ((Relativity.gam c v * (s - v * t)) • e + y,
      -(v / c ^ 2) * Relativity.gam c v * s + Relativity.gam c v * t) := by
  obtain ⟨-, hA, hC, hD⟩ := boost_along_eq hE h he hg hb
  rw [hb.2 s t y hy, hC, hD, hA]

/-- The inverse of a boost along `e` at velocity `v` in a group that meets `Causal c` is a
boost along `e` at velocity `-v`. -/
theorem boost_along_inv (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E} (he : ‖e‖ = 1)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) {v A C D : ℝ} (hb : IsBoostAlong e g v A C D) :
    IsBoostAlong e ⇑g⁻¹ (-v) (Relativity.gam c v) ((v / c ^ 2) * Relativity.gam c v)
      (Relativity.gam c v) := by
  have hv := (boost_along_eq hE h he hg hb).1
  have hsq := Relativity.gam_sq h.speed hv
  have hc2 : c ^ 2 ≠ 0 := by have := h.speed; positivity
  refine ⟨Relativity.gam_pos h.speed hv, fun s t y hy => ?_⟩
  rw [Equiv.Perm.inv_eq_iff_eq, boost_along_apply hE h he hg hb _ _ y hy]
  set γ := Relativity.gam c v
  ext
  · simp only [add_left_inj]
    congr 1
    linear_combination -s * hsq
  · simp only
    linear_combination -t * hsq

/-- Two boosts along `e` in a row, in a group that meets `Causal c`, are a boost along `e`
at Einstein's sum of the two velocities. -/
theorem boost_along_mul (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E} (he : ‖e‖ = 1)
    {g g' : Equiv.Perm (E × ℝ)} (hg : g ∈ G) (hg' : g' ∈ G) {u v A C D A' C' D' : ℝ}
    (hb : IsBoostAlong e g u A C D) (hb' : IsBoostAlong e g' v A' C' D') :
    ∃ w ∈ Set.Ioo (-c) c, (Relativity.lorentz c).mat u * (Relativity.lorentz c).mat v =
      (Relativity.lorentz c).mat w ∧ IsBoostAlong e ⇑(g * g') w (Relativity.gam c w)
        (-(w / c ^ 2) * Relativity.gam c w) (Relativity.gam c w) := by
  have hu := (boost_along_eq hE h he hg hb).1
  have hv := (boost_along_eq hE h he hg' hb').1
  obtain ⟨w, hw, hmat⟩ := (Relativity.lorentz_relativity c h.speed).comp u hu v hv
  obtain ⟨c00, c01, c10, c11⟩ := Relativity.mat_mul_entries _ u v w hmat
  simp only [Relativity.lorentz] at c00 c01 c10 c11
  refine ⟨w, hw, hmat, Relativity.gam_pos h.speed hw, fun s t y hy => ?_⟩
  rw [Equiv.Perm.mul_apply, boost_along_apply hE h he hg' hb' s t y hy,
    boost_along_apply hE h he hg hb _ _ y hy]
  ext
  · simp only [add_left_inj]
    congr 1
    linear_combination s * c00 + t * c01
  · simp only
    linear_combination s * c10 + t * c11

/-- **The boosts along one direction meet the relativity principle of `Relativity.lean`.**
Let space have at least two (finitely many) dimensions, let the group `G` meet `Causal c`
(S1 and S2), and let `e` be a unit vector. Let `F` be a family of changes of frame in the sense
of `Relativity.Frames` such that
* every frame of `F` is a member of `G` that is a boost along `e` with the coefficients of `F`
  (`hreal`),
* `F` has a frame at every velocity at which `G` has a boost along `e` (`hall`), and
* some frame of `F` moves (`hmove`).
Then `F` meets `Frames.Relativity`, including isotropy, reciprocity and closure, which
`Relativity.lean` assumes, and `C v = -(v / c ^ 2) A v`, that is `K = 1 / c ^ 2`. Moreover
every velocity of `F` is below `c`, `A v = gam c v` and `D v = A v`. Besides S1, S2 and the
dimension, what is assumed is the form of a boost (`IsBoostAlong`: it keeps the places
orthogonal to `e` and the direction of `e`), `hall` and `hmove`; clock-rate reciprocity is not
assumed. -/
theorem frames_of_relativity (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E}
    (he : ‖e‖ = 1) (F : Relativity.Frames)
    (hreal : ∀ v ∈ F.Vel, ∃ g ∈ G, IsBoostAlong e g v (F.A v) (F.C v) (F.D v))
    (hall : ∀ v A C D : ℝ, (∃ g ∈ G, IsBoostAlong e g v A C D) → v ∈ F.Vel)
    (hmove : ∃ v ∈ F.Vel, v ≠ 0) :
    F.Relativity ∧ ∀ v ∈ F.Vel, v ∈ Set.Ioo (-c) c ∧ F.A v = Relativity.gam c v ∧
      F.C v = -(v / c ^ 2) * F.A v ∧ F.D v = F.A v := by
  have hcoef : ∀ v ∈ F.Vel, v ∈ Set.Ioo (-c) c ∧ F.A v = Relativity.gam c v ∧
      F.C v = -(v / c ^ 2) * F.A v ∧ F.D v = F.A v := fun v hv => by
    obtain ⟨g, hg, hb⟩ := hreal v hv
    exact boost_along_eq hE h he hg hb
  have hmat : ∀ v ∈ F.Vel, F.mat v = (Relativity.lorentz c).mat v := fun v hv => by
    obtain ⟨-, hA, hC, hD⟩ := hcoef v hv
    rw [Relativity.Frames.mat, Relativity.Frames.mat, hC, hD, hA]
    rfl
  have hneg : ∀ v ∈ F.Vel, -v ∈ F.Vel := fun v hv => by
    obtain ⟨g, hg, hb⟩ := hreal v hv
    exact hall _ _ _ _ ⟨g⁻¹, G.inv_mem hg, boost_along_inv hE h he hg hb⟩
  have hgn : ∀ v ∈ F.Vel, F.A (-v) = F.A v := fun v hv => by
    rw [(hcoef _ (hneg v hv)).2.1, (hcoef v hv).2.1, Relativity.gam_neg]
  refine ⟨⟨hneg, hmove, hgn, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun u hu v hv => ?_⟩,
    hcoef⟩
  · rw [(hcoef _ (hneg v hv)).2.2.1, (hcoef v hv).2.2.1, hgn v hv]
    ring
  · rw [(hcoef _ (hneg v hv)).2.2.2, (hcoef v hv).2.2.2, hgn v hv]
  · rw [hmat v hv, hmat _ (hneg v hv)]
    exact (Relativity.lorentz_relativity c h.speed).inv v (hcoef v hv).1
  · obtain ⟨g, hg, hb⟩ := hreal u hu
    obtain ⟨g', hg', hb'⟩ := hreal v hv
    obtain ⟨w, -, hw, hbw⟩ := boost_along_mul hE h he hg hg' hb hb'
    have hwF := hall _ _ _ _ ⟨g * g', G.mul_mem hg hg', hbw⟩
    exact ⟨w, hwF, by rw [hmat u hu, hmat v hv, hmat w hwF, hw]⟩

end Boosts

/-- **The family of all boosts along `e` in `G`.** Its velocities are those at which `G` has a
boost along `e`, and its coefficients are Einstein's, those of `Relativity.lorentz c`. By
`boost_along_eq` these are the coefficients of the boosts themselves when `G` meets
`Causal c` and space has at least two dimensions. -/
noncomputable def boostFrames (c : ℝ) (e : E) (G : Subgroup (Equiv.Perm (E × ℝ))) :
    Relativity.Frames :=
  { Relativity.lorentz c with Vel := {v | ∃ g ∈ G, ∃ A C D : ℝ, IsBoostAlong e g v A C D} }

/-- **The boosts along one direction of a group that meets S1 and S2 form a family that meets
the relativity principle of `Relativity.lean`.** Let space have at least two (finitely many)
dimensions, let the group `G` meet `Causal c`, let `e` be a unit vector, and let `G` have a
boost along `e` at some velocity other than 0. Then the family `boostFrames c e G` of all the
boosts along `e` in `G` meets `Frames.Relativity`, and all its velocities lie between `-c` and
`c`. This is `frames_of_relativity` for this family, where `hreal` is `boost_along_eq` and
`hall` holds by the definition of the family. -/
theorem boostFrames_relativity {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))}
    (hE : 2 ≤ finrank ℝ E) (h : Causal c G) {e : E} (he : ‖e‖ = 1)
    (hmove : ∃ g ∈ G, ∃ v A C D : ℝ, v ≠ 0 ∧ IsBoostAlong e g v A C D) :
    (boostFrames c e G).Relativity ∧ (boostFrames c e G).Vel ⊆ Set.Ioo (-c) c := by
  have hreal : ∀ v ∈ (boostFrames c e G).Vel, ∃ g ∈ G, IsBoostAlong e g v
      ((boostFrames c e G).A v) ((boostFrames c e G).C v) ((boostFrames c e G).D v) := by
    rintro v ⟨g, hg, A, C, D, hb⟩
    obtain ⟨-, hA, hC, hD⟩ := boost_along_eq hE h he hg hb
    subst hD
    subst hC
    subst hA
    exact ⟨g, hg, hb⟩
  have hall : ∀ v A C D : ℝ, (∃ g ∈ G, IsBoostAlong e g v A C D) →
      v ∈ (boostFrames c e G).Vel := fun v A C D ⟨g, hg, hb⟩ => ⟨g, hg, A, C, D, hb⟩
  obtain ⟨g, hg, v, A, C, D, hv0, hb⟩ := hmove
  obtain ⟨hR, hcoef⟩ := frames_of_relativity hE h he _ hreal hall
    ⟨v, ⟨g, hg, A, C, D, hb⟩, hv0⟩
  exact ⟨hR, fun w hw => (hcoef w hw).1⟩

/-! ## Witness and counterexamples in 3+1 dimensions -/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Poincaré group meets `Causal c`. -/
theorem causal_poincareGroup {c : ℝ} (hc : 0 < c) : Causal c (poincareGroup hc.ne') :=
  (relativity_poincareGroup hc).toCausal

/-- Einstein's boost at velocity `v` along the x axis, as a matrix in the coordinates
`(c t, x, y, z)`: `c t' = γ (c t - (v / c) x)`, `x' = γ (x - (v / c) c t)`, with
`γ = gam c v`. -/
noncomputable def boostAlongMatrix (c v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Relativity.gam c v, -(Relativity.gam c v * (v / c)), 0, 0;
    -(Relativity.gam c v * (v / c)), Relativity.gam c v, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- For `|v| < c` this matrix is a change of frame. -/
theorem isFrame_boostAlongMatrix {c v : ℝ} (hc : 0 < c) (hv : v ∈ Set.Ioo (-c) c) :
    Wigner.IsFrame (boostAlongMatrix c v) := by
  have hs := Relativity.gam_sq hc hv
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [boostAlongMatrix, Gauge.metric]
  all_goals first | ring1 | linear_combination hs | linear_combination -hs

/-- Einstein's boost at velocity `v` along the x axis, as a member of the Poincaré group. -/
noncomputable def boostAlongMap {c v : ℝ} (hc : 0 < c) (hv : v ∈ Set.Ioo (-c) c) :
    Equiv.Perm (E3 × ℝ) :=
  poincareMap hc.ne' (Wigner.mkFrame (boostAlongMatrix c v) (isFrame_boostAlongMatrix hc hv)
    (by simpa [boostAlongMatrix] using Relativity.gam_pos hc hv)) 0

/-- Einstein's boost along the x axis is a boost along the unit vector of the x axis, with the
coefficients of `Relativity.lorentz c`. -/
theorem isBoostAlong_boostAlongMap {c v : ℝ} (hc : 0 < c) (hv : v ∈ Set.Ioo (-c) c) :
    IsBoostAlong (EuclideanSpace.single 0 1 : E3) (boostAlongMap hc hv) v
      ((Relativity.lorentz c).A v) ((Relativity.lorentz c).C v) ((Relativity.lorentz c).D v) := by
  refine ⟨Relativity.gam_pos hc hv, fun s t y hy => ?_⟩
  rw [EuclideanSpace.inner_single_left] at hy
  simp only [map_one, one_mul] at hy
  have hc0 : c ≠ 0 := hc.ne'
  rw [boostAlongMap, poincareMap_apply, add_zero, Wigner.toMatrix_mkFrame, lorentzPart_apply]
  ext i <;> try fin_cases i
  all_goals simp [stretch_apply, ofCoords, toCoords, boostAlongMatrix, hy, Relativity.lorentz]
  all_goals field_simp
  all_goals ring

/-- **Witness: Minkowski space with the Poincaré group.** For three-dimensional Euclidean space
and any top speed `c > 0`, the Poincaré group, the unit vector of the x axis and Einstein's
family `Relativity.lorentz c` meet every hypothesis of `frames_of_relativity`: the Poincaré
group meets `Causal c`, each frame of the family, at a velocity `v` with `|v| < c`, is a boost
along the x axis in the Poincaré group, the Poincaré group has no boost along the x axis at any
other velocity, and a frame moves. -/
theorem frames_witness {c : ℝ} (hc : 0 < c) :
    2 ≤ finrank ℝ E3 ∧ Causal c (poincareGroup hc.ne') ∧
      ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 ∧
      (∀ v ∈ (Relativity.lorentz c).Vel, ∃ g ∈ poincareGroup hc.ne',
        IsBoostAlong (EuclideanSpace.single 0 1 : E3) g v ((Relativity.lorentz c).A v)
          ((Relativity.lorentz c).C v) ((Relativity.lorentz c).D v)) ∧
      (∀ v A C D : ℝ, (∃ g ∈ poincareGroup hc.ne',
        IsBoostAlong (EuclideanSpace.single 0 1 : E3) g v A C D) →
          v ∈ (Relativity.lorentz c).Vel) ∧
      ∃ v ∈ (Relativity.lorentz c).Vel, v ≠ 0 := by
  have hE : 2 ≤ finrank ℝ E3 := by simp
  have he : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  refine ⟨hE, causal_poincareGroup hc, he, fun v hv => ⟨_, ⟨_, _, rfl⟩,
    isBoostAlong_boostAlongMap hc hv⟩, fun v A C D ⟨g, hg, hb⟩ =>
      (boost_along_eq hE (causal_poincareGroup hc) he hg hb).1,
    c / 2, ⟨by linarith, by linarith⟩, by positivity⟩

/-- **Witness for `boostFrames_relativity`.** In 3+1 dimensions, for every `c > 0`, the
Poincaré group has a boost along the x axis at a velocity other than 0, and the family of all
its boosts along the x axis is Einstein's family `Relativity.lorentz c`. -/
theorem boostFrames_poincareGroup {c : ℝ} (hc : 0 < c) :
    (∃ g ∈ poincareGroup hc.ne', ∃ v A C D : ℝ, v ≠ 0 ∧
      IsBoostAlong (EuclideanSpace.single 0 1 : E3) g v A C D) ∧
    boostFrames c (EuclideanSpace.single 0 1 : E3) (poincareGroup hc.ne') =
      Relativity.lorentz c := by
  obtain ⟨hE, hC, he, hreal, hall, -⟩ := frames_witness hc
  have hv : c / 2 ∈ Set.Ioo (-c) c := ⟨by linarith, by linarith⟩
  refine ⟨⟨_, ⟨_, _, rfl⟩, c / 2, _, _, _, by positivity, isBoostAlong_boostAlongMap hc hv⟩, ?_⟩
  have hV : {v | ∃ g ∈ poincareGroup hc.ne', ∃ A C D : ℝ,
      IsBoostAlong (EuclideanSpace.single 0 1 : E3) g v A C D} = Set.Ioo (-c) c := by
    ext v
    constructor
    · rintro ⟨g, hg, A, C, D, hb⟩
      exact hall v A C D ⟨g, hg, hb⟩
    · intro hv
      obtain ⟨g, hg, hb⟩ := hreal v hv
      exact ⟨g, hg, _, _, _, hb⟩
  rw [boostFrames, hV]
  rfl

/-- **Counterexample: the family must have a frame at every velocity at which the group has a
boost.** Keep only the two velocities `c / 2` and `-c / 2` of Einstein's family. In 3+1
dimensions with the Poincaré group, which meets `Causal c`, every frame of this family is a
boost along the x axis in the group, and the frame at `c / 2` moves. The group has a boost
along the x axis at velocity 0 (the identity), which the family lacks, so `hall` fails; and the
family does not meet `Frames.Relativity`, because two boosts at `c / 2` make a boost at
`4 c / 5`. So every hypothesis of `frames_of_relativity` but `hall` holds, and its conclusion
fails. -/
theorem two_speeds_not_relativity {c : ℝ} (hc : 0 < c) :
    Causal c (poincareGroup hc.ne') ∧
    (∀ v ∈ ({c / 2, -(c / 2)} : Set ℝ), ∃ g ∈ poincareGroup hc.ne',
      IsBoostAlong (EuclideanSpace.single 0 1 : E3) g v ((Relativity.lorentz c).A v)
        ((Relativity.lorentz c).C v) ((Relativity.lorentz c).D v)) ∧
    ¬ (∀ v A C D : ℝ, (∃ g ∈ poincareGroup hc.ne',
        IsBoostAlong (EuclideanSpace.single 0 1 : E3) g v A C D) →
          v ∈ ({c / 2, -(c / 2)} : Set ℝ)) ∧
    (∃ v ∈ ({c / 2, -(c / 2)} : Set ℝ), v ≠ 0) ∧
    ¬ ({ Relativity.lorentz c with Vel := {c / 2, -(c / 2)} } : Relativity.Frames).Relativity := by
  refine ⟨causal_poincareGroup hc, ?_, ?_, ⟨c / 2, Or.inl rfl, by positivity⟩, ?_⟩
  · intro v hv
    have hv' : v ∈ (Relativity.lorentz c).Vel := by
      rcases hv with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    exact ⟨_, ⟨_, _, rfl⟩, isBoostAlong_boostAlongMap hc hv'⟩
  · intro H
    have h0 : (0 : ℝ) ∈ Set.Ioo (-c) c := ⟨by linarith, by linarith⟩
    have := H 0 _ _ _ ⟨_, ⟨_, _, rfl⟩, isBoostAlong_boostAlongMap hc h0⟩
    rcases this with h1 | h1
    · linarith
    · rw [Set.mem_singleton_iff] at h1
      linarith
  · intro h
    have hm : c / 2 ∈ ({c / 2, -(c / 2)} : Set ℝ) := Or.inl rfl
    obtain ⟨w, hw, hmat⟩ := h.comp _ hm _ hm
    have hK : ∀ v ∈ ({c / 2, -(c / 2)} : Set ℝ),
        (-(v / c ^ 2) * Relativity.gam c v) = -(1 / c ^ 2) * v * Relativity.gam c v :=
      fun v _ => by ring
    have := Relativity.velocity_addition _ h (1 / c ^ 2) hK hm hm hmat
    have hc0 : c ≠ 0 := hc.ne'
    rcases hw with rfl | hw
    · field_simp at this
      nlinarith
    · simp only [Set.mem_singleton_iff] at hw
      subst hw
      field_simp at this
      nlinarith

/-- The mirror `x ↦ -x` of the x axis, as a matrix in the coordinates `(c t, x, y, z)`. -/
noncomputable def mirrorMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, 1]

/-- The mirror is a change of frame. -/
theorem isFrame_mirrorMatrix : Wigner.IsFrame mirrorMatrix := by
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [mirrorMatrix, Gauge.metric]

/-- **Keeping the direction of the x axis is not derived.** For every top speed `c > 0` the
Poincaré group, which meets `Relativity c` (`relativity_poincareGroup`) and so `Causal c`,
contains the mirror `(x, y, z, t) ↦ (-x, y, z, t)`. It has the form of a boost along the x axis
at velocity 0 with `A = -1`, `C = 0`, `D = 1` (`IsBoostForm`), so it meets every condition of
`IsBoostAlong` except `0 < A`. -/
theorem mirror_mem_poincareGroup {c : ℝ} (hc : 0 < c) :
    ∃ g ∈ poincareGroup hc.ne', IsBoostForm (EuclideanSpace.single 0 1 : E3) g 0 (-1) 0 1 := by
  refine ⟨poincareMap hc.ne' (Wigner.mkFrame mirrorMatrix isFrame_mirrorMatrix
    (by simp [mirrorMatrix])) 0, ⟨_, _, rfl⟩, ?_⟩
  intro s t y hy
  rw [EuclideanSpace.inner_single_left] at hy
  simp only [map_one, one_mul] at hy
  have hc0 : c ≠ 0 := hc.ne'
  rw [poincareMap_apply, add_zero, Wigner.toMatrix_mkFrame, lorentzPart_apply]
  ext i <;> try fin_cases i
  all_goals simp [stretch_apply, ofCoords, toCoords, mirrorMatrix, hy, Matrix.mulVec_diagonal]
  all_goals field_simp

/-- Einstein's family with the sign of `A` turned: the boost at velocity `v` followed by the
mirror of the x axis, `x' = -gam c v (x - v t)`, `t' = gam c v (t - v x / c ^ 2)`. -/
noncomputable def mirrorFrames (c : ℝ) : Relativity.Frames :=
  { Relativity.lorentz c with A := fun v => -Relativity.gam c v }

/-- **Counterexample: a boost must keep the direction of `e`.** Replace `IsBoostAlong` by
`IsBoostForm`, which drops `0 < A`, in the hypotheses of `frames_of_relativity`. In 3+1
dimensions with the Poincaré group (which meets `Causal c`) and the x axis, the family
`mirrorFrames c` of Einstein's boosts followed by the mirror of the x axis meets them all: each
of its frames is a member of the group of the form of a boost with its coefficients, every
member of that form has a velocity of the family, and a frame moves. Yet it does not meet
`Frames.Relativity`: undoing the frame at `c / 2` is not the frame at `-c / 2`. -/
theorem mirrorFrames_not_relativity {c : ℝ} (hc : 0 < c) :
    (∀ v ∈ (mirrorFrames c).Vel, ∃ g ∈ poincareGroup hc.ne',
      IsBoostForm (EuclideanSpace.single 0 1 : E3) g v ((mirrorFrames c).A v)
        ((mirrorFrames c).C v) ((mirrorFrames c).D v)) ∧
    (∀ v A C D : ℝ, (∃ g ∈ poincareGroup hc.ne',
        IsBoostForm (EuclideanSpace.single 0 1 : E3) g v A C D) → v ∈ (mirrorFrames c).Vel) ∧
    (∃ v ∈ (mirrorFrames c).Vel, v ≠ 0) ∧ ¬ (mirrorFrames c).Relativity := by
  have hE : 2 ≤ finrank ℝ E3 := by simp
  have he : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  have hv2 : c / 2 ∈ Set.Ioo (-c) c := ⟨by linarith, by linarith⟩
  refine ⟨fun v hv => ?_, fun v A C D ⟨g, hg, hb⟩ =>
    (boost_form_eq hE (causal_poincareGroup hc) he hg hb).1, ⟨c / 2, hv2, by positivity⟩, ?_⟩
  · obtain ⟨m, hm, hmf⟩ := mirror_mem_poincareGroup hc
    refine ⟨m * boostAlongMap hc hv, (poincareGroup hc.ne').mul_mem hm ⟨_, _, rfl⟩, ?_⟩
    intro s t y hy
    rw [Equiv.Perm.mul_apply, (isBoostAlong_boostAlongMap hc hv).2 s t y hy, hmf _ _ y hy]
    simp only [mirrorFrames, Relativity.lorentz]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [add_left_inj]
      congr 1
      ring
    · dsimp only
      ring
  · intro hR
    have h00 := congrFun (congrFun (hR.inv (c / 2) hv2) 0) 0
    have hs := Relativity.gam_sq hc hv2
    simp only [Relativity.Frames.mat, mirrorFrames, Relativity.lorentz, Relativity.gam_neg,
      Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp at h00
    have hc0 : c ≠ 0 := hc.ne'
    field_simp at hs h00
    nlinarith

/-- **Counterexample: a moving frame is needed.** The group with only the identity meets
`Causal c`. Its only boost along a unit vector `e` is the identity, at velocity 0. The
family `Relativity.lorentz c` cut down to the velocity 0 meets `hreal` and `hall` of
`frames_of_relativity` for this group, but no frame moves, so it does not meet
`Frames.Relativity`; nor does the family `boostFrames c e ⊥` of all its boosts along `e`. -/
theorem bot_not_relativity {c : ℝ} (hc : 0 < c) {e : E} (he : ‖e‖ = 1) :
    Causal c (⊥ : Subgroup (Equiv.Perm (E × ℝ))) ∧
    (∀ v ∈ ({0} : Set ℝ), ∃ g ∈ (⊥ : Subgroup (Equiv.Perm (E × ℝ))),
      IsBoostAlong e g v ((Relativity.lorentz c).A v) ((Relativity.lorentz c).C v)
        ((Relativity.lorentz c).D v)) ∧
    (∀ v A C D : ℝ, (∃ g ∈ (⊥ : Subgroup (Equiv.Perm (E × ℝ))), IsBoostAlong e g v A C D) →
      v ∈ ({0} : Set ℝ)) ∧
    ¬ ({ Relativity.lorentz c with Vel := {0} } : Relativity.Frames).Relativity ∧
    ¬ (boostFrames c e (⊥ : Subgroup (Equiv.Perm (E × ℝ)))).Relativity := by
  have hzero : ∀ v A C D : ℝ,
      (∃ g ∈ (⊥ : Subgroup (Equiv.Perm (E × ℝ))), IsBoostAlong e g v A C D) →
        v ∈ ({0} : Set ℝ) := by
    rintro v A C D ⟨g, hg, hA, hb⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    have h1 := congrArg Prod.fst (hb 0 1 0 (inner_zero_right _))
    simp only [Equiv.Perm.coe_one, id_eq, zero_smul, add_zero, zero_sub, mul_one] at h1
    have he0 : e ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he
      exact zero_ne_one he
    have h2 : A * -v = 0 := by
      rcases smul_eq_zero.mp h1.symm with h3 | h3
      · exact h3
      · exact absurd h3 he0
    rw [Set.mem_singleton_iff]
    nlinarith [mul_eq_zero.mp h2]
  refine ⟨⟨hc, fun g hg p q hpq => ?_⟩, fun v hv => ?_, hzero, fun h => ?_, fun h => ?_⟩
  · rw [Subgroup.mem_bot] at hg
    subst hg
    exact hpq
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨1, Subgroup.one_mem _, ?_, fun s t y _ => ?_⟩
    · simp [Relativity.lorentz, Relativity.gam]
    · simp [Relativity.lorentz, Relativity.gam]
  · obtain ⟨v, hv, hv0⟩ := h.exists_ne
    exact hv0 hv
  · obtain ⟨v, ⟨g, hg, A, C, D, hb⟩, hv0⟩ := h.exists_ne
    exact hv0 (hzero v A C D ⟨g, hg, hb⟩)

end FromAxioms.Causality
