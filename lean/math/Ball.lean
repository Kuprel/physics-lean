import Mathlib
import math.Irreducible

/-!
# Step 2: the bit is a ball

The page's Step 2 has four moves. Reversible changes are symmetries of the state space.
In suitable coordinates they are rotations about a center that none of them moves. Pure
states then lie on a sphere. And the sphere has no bald patch, so the states fill a ball.

This file checks the last two moves and the measurement rule that follows from the shape.
The center is taken as the origin `0` of a real inner product space `E`, and reversible
changes are taken to be linear maps that keep lengths (rotations and reflections).

* `pure_states_on_a_sphere`: if rotations can take any pure state to any other, all pure
  states are equally far from the center.
* `frontier_pure_of_faces_points`: if a yes or no measurement is certain to say yes on at
  most one state, every boundary state is pure.
* `ball_of_frontier_on_sphere`: a compact convex set around the center whose whole boundary
  lies on the unit sphere is the unit ball.
* `bit_is_a_ball`: the three together. This is Step 2 as one statement.
* `born_rule_on_the_ball`: the measurement rule `P(yes) = (1 + n · r) / 2`.
* `distinguishable_iff_opposite`, `no_three_distinguishable`: only opposite points of the
  ball can be told apart with certainty, so a ball holds exactly one bit.

No finite dimension or completeness is assumed anywhere. Compactness of the state space is
a hypothesis where it is needed.
-/

namespace Theory.Ball

open Set Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pure states lie on a sphere.** Suppose reversible changes act as rotations or
reflections about the center (maps that keep lengths), and any pure state can be turned
into any other. Then all pure states are at the same distance from the center. -/
theorem pure_states_on_a_sphere (S : Set E) (G : Set (E ≃ₗᵢ[ℝ] E))
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g ∈ G, g a = b) :
    ∃ r : ℝ, S.extremePoints ℝ ⊆ sphere 0 r := by
  rcases (S.extremePoints ℝ).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact ⟨0, by rw [h]; exact empty_subset _⟩
  · refine ⟨‖a‖, fun b hb => ?_⟩
    obtain ⟨g, -, rfl⟩ := htrans a ha b hb
    rw [mem_sphere_zero_iff_norm]
    exact g.norm_map a

/-- **The sphere has no bald patch, first half.** Suppose every yes or no measurement is
certain to say yes on at most one state. In symbols: a nonzero linear rule `f` takes its
largest value on the state space at no more than one point. Then every state on the
boundary of the state space is pure.

On the page this hypothesis comes from exact bit tests and the subspace conditions. exact bit tests says the measurement can be done. the subspace conditions
says the states that are certain to answer yes form a one-level system, and a one-level
system has a single state. -/
theorem frontier_pure_of_faces_points (S : Set E) (hconv : Convex ℝ S) (hclosed : IsClosed S)
    (hint : (interior S).Nonempty)
    (hface : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    frontier S ⊆ S.extremePoints ℝ := by
  intro x hx
  rw [hclosed.frontier_eq] at hx
  obtain ⟨hxS, hxint⟩ := hx
  -- a measurement that is largest at `x`: a supporting plane of `S` at `x`
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hxint
  have hf0 : f ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hint
    simpa using hf a ha
  have hmax : ∀ z ∈ S, f z ≤ f x := by
    have hsub : closure (interior S) ⊆ {z | f z ≤ f x} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    intro z hz
    apply hsub
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hz
  rw [mem_extremePoints]
  refine ⟨hxS, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hxeq⟩ := hseg
  have hfx : f x = a * f x₁ + b * f x₂ := by
    rw [← hxeq]; simp
  have h1 := hmax x₁ hx₁
  have h2 := hmax x₂ hx₂
  -- both ingredients of the mixture also make `f` largest
  have hsum : a * (f x - f x₁) + b * (f x - f x₂) = 0 := by
    have h : a * (f x - f x₁) + b * (f x - f x₂) = (a + b) * f x - (a * f x₁ + b * f x₂) := by
      ring
    rw [h, hab, ← hfx]; ring
  have e1 : f x₁ = f x := by
    refine le_antisymm h1 ?_
    by_contra hlt
    rw [not_le] at hlt
    have p1 : 0 < a * (f x - f x₁) := mul_pos ha (sub_pos.2 hlt)
    have p2 : 0 ≤ b * (f x - f x₂) := mul_nonneg hb.le (sub_nonneg.2 h2)
    linarith
  have e2 : f x₂ = f x := by
    refine le_antisymm h2 ?_
    by_contra hlt
    rw [not_le] at hlt
    have p1 : 0 ≤ a * (f x - f x₁) := mul_nonneg ha.le (sub_nonneg.2 h1)
    have p2 : 0 < b * (f x - f x₂) := mul_pos hb (sub_pos.2 hlt)
    linarith
  have m1 : ∀ z ∈ S, f z ≤ f x₁ := fun z hz => by rw [e1]; exact hmax z hz
  have m2 : ∀ z ∈ S, f z ≤ f x₂ := fun z hz => by rw [e2]; exact hmax z hz
  exact ⟨hface f hf0 x₁ hx₁ x hxS m1 hmax, hface f hf0 x₂ hx₂ x hxS m2 hmax⟩

/-- Walk from the center in any direction `x`. There is a last point of the state space on
that ray, and it lies on the boundary. -/
lemma exists_last_point_on_ray (S : Set E) (hcomp : IsCompact S) (h0 : (0:E) ∈ interior S)
    (x : E) (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ frontier S ∧ ∀ s : ℝ, s • x ∈ S → s ≤ t := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxn' : ‖x‖ ≠ 0 := hxn.ne'
  have hTclosed : IsClosed {t : ℝ | t • x ∈ S} :=
    hcomp.isClosed.preimage (by fun_prop : Continuous fun t : ℝ => t • x)
  have hTbdd : Bornology.IsBounded {t : ℝ | t • x ∈ S} := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R / ‖x‖, fun t ht => ?_⟩
    have h : ‖t • x‖ ≤ R := hR _ ht
    rw [norm_smul] at h
    rw [le_div_iff₀ hxn]
    exact h
  have hTcomp : IsCompact {t : ℝ | t • x ∈ S} :=
    Metric.isCompact_of_isClosed_isBounded hTclosed hTbdd
  have h0T : (0:ℝ) ∈ {t : ℝ | t • x ∈ S} := by
    show (0:ℝ) • x ∈ S
    rw [zero_smul]; exact interior_subset h0
  obtain ⟨t, htT, htmax⟩ := hTcomp.exists_isGreatest ⟨0, h0T⟩
  have htS : t • x ∈ S := htT
  have hmax : ∀ s : ℝ, s • x ∈ S → s ≤ t := fun s hs => htmax hs
  -- a small ball around the center lies in `S`, so the ray gets a positive distance
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have hstep : (ε / (2 * ‖x‖)) • x ∈ S := by
    apply hball
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp
    rw [h]; linarith
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) (hmax _ hstep)
  refine ⟨t, htpos, ?_, hmax⟩
  rw [hcomp.isClosed.frontier_eq]
  refine ⟨htS, fun hint => ?_⟩
  -- if the last point were inside, the ray could go a little further
  obtain ⟨δ, hδ, hball'⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hmem : (t + δ / (2 * ‖x‖)) • x ∈ S := by
    apply hball'
    rw [mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp
    rw [h]; linarith
  have h1 := hmax _ hmem
  have h2 : 0 < δ / (2 * ‖x‖) := by positivity
  linarith

/-- A compact convex set around the center whose whole boundary lies on the sphere of
radius `r` is the ball of radius `r`. -/
theorem ball_of_frontier_on_sphere_radius (S : Set E) (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (h0 : (0:E) ∈ interior S) {r : ℝ} (hr : 0 < r)
    (hfr : frontier S ⊆ sphere 0 r) : S = closedBall 0 r := by
  have h0S : (0:E) ∈ S := interior_subset h0
  ext x
  rw [mem_closedBall_zero_iff]
  by_cases hx : x = 0
  · subst hx
    simp [h0S, hr.le]
  obtain ⟨t, ht, htfr, htmax⟩ := exists_last_point_on_ray S hcomp h0 x hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnorm : t * ‖x‖ = r := by
    have h := hfr htfr
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg ht.le] at h
    exact h
  constructor
  · intro hxS
    have h1 : (1:ℝ) ≤ t := htmax 1 (by rwa [one_smul])
    have h2 : 1 * ‖x‖ ≤ t * ‖x‖ := mul_le_mul_of_nonneg_right h1 hxn.le
    linarith
  · intro hle
    have htS : t • x ∈ S := by
      have h := htfr
      rw [hcomp.isClosed.frontier_eq] at h
      exact h.1
    have h1 : 1 ≤ t := by
      by_contra h
      rw [not_le] at h
      have h2 : 0 < (1 - t) * ‖x‖ := mul_pos (sub_pos.2 h) hxn
      nlinarith
    have hx' : x = t⁻¹ • (t • x) := by rw [inv_smul_smul₀ ht.ne']
    rw [hx']
    exact hconv.smul_mem_of_zero_mem h0S htS ⟨by positivity, inv_le_one_of_one_le₀ h1⟩

/-- **The sphere has no bald patch, second half.** A compact convex set around the center
whose whole boundary lies on the unit sphere is the unit ball. -/
theorem ball_of_frontier_on_sphere (S : Set E) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0:E) ∈ interior S) (hfr : frontier S ⊆ sphere 0 1) : S = closedBall 0 1 :=
  ball_of_frontier_on_sphere_radius S hcomp hconv h0 one_pos hfr

/-- **Step 2: the bit is a ball.** Take a compact convex state space with the center inside
it. Suppose its pure states lie on the unit sphere. Suppose also that a yes or no
measurement is certain to say yes on at most one state. Then the state space is the solid
unit ball. Pure states are the surface and mixed states are the inside. -/
theorem bit_is_a_ball (S : Set E) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0:E) ∈ interior S) (hpure : S.extremePoints ℝ ⊆ sphere 0 1)
    (hface : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    S = closedBall 0 1 :=
  ball_of_frontier_on_sphere S hcomp hconv h0
    ((frontier_pure_of_faces_points S hconv hcomp.isClosed ⟨0, h0⟩ hface).trans hpure)

/-- **Step 2 with pure-state reachability in place of the sphere.** Take a compact convex state space with the
center inside it. Suppose reversible changes act as rotations or reflections about the
center and can take any pure state to any other. Suppose also that a yes or no measurement
is certain to say yes on at most one state. Then the state space is a solid ball of some
positive radius. Choosing the unit of length makes the radius 1. -/
theorem bit_is_a_ball_of_transitive (S : Set E) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0:E) ∈ interior S) (G : Set (E ≃ₗᵢ[ℝ] E))
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g ∈ G, g a = b)
    (hface : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    ∃ r : ℝ, 0 < r ∧ S = closedBall 0 r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- a space with a single point: the state space and every ball are that point
    refine ⟨1, one_pos, ?_⟩
    rw [Subsingleton.eq_univ_of_nonempty (s := S) ⟨0, interior_subset h0⟩,
      Subsingleton.eq_univ_of_nonempty (s := closedBall (0:E) 1)
        (nonempty_closedBall.2 zero_le_one)]
  · obtain ⟨r, hr⟩ := pure_states_on_a_sphere S G htrans
    have hfr : frontier S ⊆ sphere 0 r :=
      (frontier_pure_of_faces_points S hconv hcomp.isClosed ⟨0, h0⟩ hface).trans hr
    obtain ⟨x, hx⟩ := exists_ne (0:E)
    obtain ⟨t, ht, htfr, -⟩ := exists_last_point_on_ray S hcomp h0 x hx
    have hrpos : 0 < r := by
      have h := hfr htfr
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg ht.le] at h
      rw [← h]
      exact mul_pos ht (norm_pos_iff.2 hx)
    exact ⟨r, hrpos, ball_of_frontier_on_sphere_radius S hcomp hconv h0 hrpos hfr⟩

/-- **The measurement rule comes with the shape.** On the unit ball, take a straight-line
rule `r ↦ α + ⟪w, r⟫` whose values stay between 0 and 1. Suppose it says yes for sure at
the surface point `n` and no for sure at the opposite point `-n`. Then it is exactly
`P(yes) = (1 + n · r) / 2`. This is the Born rule for a bit. -/
theorem born_rule_on_the_ball (n w : E) (α : ℝ) (hn : ‖n‖ = 1)
    (hrange : ∀ r : E, ‖r‖ ≤ 1 → 0 ≤ α + ⟪w, r⟫_ℝ ∧ α + ⟪w, r⟫_ℝ ≤ 1)
    (hyes : α + ⟪w, n⟫_ℝ = 1) (hno : α + ⟪w, -n⟫_ℝ = 0) :
    ∀ r : E, α + ⟪w, r⟫_ℝ = (1 + ⟪n, r⟫_ℝ) / 2 := by
  rw [inner_neg_right] at hno
  have hα : α = 1 / 2 := by linarith
  have hwn : ⟪w, n⟫_ℝ = 1 / 2 := by linarith
  -- the rule never exceeds 1, so `w` is no longer than 1/2
  have hwle : ‖w‖ ≤ 1 / 2 := by
    by_cases hw : w = 0
    · rw [hw, norm_zero]; norm_num
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hunit : ‖‖w‖⁻¹ • w‖ ≤ 1 :=
        le_of_eq (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne'])
      have h := (hrange _ hunit).2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hwpos.ne', one_mul] at h
      linarith
  -- `w` has length at most 1/2 and overlap 1/2 with the unit vector `n`, so `w = n / 2`
  have hw : w = (1 / 2 : ℝ) • n := by
    have hy : ‖(1 / 2 : ℝ) • n‖ = 1 / 2 := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by norm_num)]
    have hsq : ‖w - (1 / 2 : ℝ) • n‖ ^ 2 = ‖w‖ ^ 2 - 1 / 4 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hwn, hy]; ring
    have hle : ‖w - (1 / 2 : ℝ) • n‖ ^ 2 ≤ 0 := by
      rw [hsq]
      have hprod : 0 ≤ ‖w‖ * (1 / 2 - ‖w‖) := mul_nonneg (norm_nonneg w) (sub_nonneg.2 hwle)
      nlinarith [norm_nonneg w]
    have hz : ‖w - (1 / 2 : ℝ) • n‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hz))
  intro r
  rw [hw, real_inner_smul_left, hα]
  ring

/-- **Only opposite points can be told apart.** Take two states `r` and `s` of the unit
ball. Suppose some yes or no measurement says yes for sure on `r` and no for sure on `s`.
Then `r` is a pure state, on the surface, and `s` is the point opposite to it. -/
theorem distinguishable_iff_opposite (r s w : E) (α : ℝ) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hrange : ∀ r : E, ‖r‖ ≤ 1 → 0 ≤ α + ⟪w, r⟫_ℝ ∧ α + ⟪w, r⟫_ℝ ≤ 1)
    (h1 : α + ⟪w, r⟫_ℝ = 1) (h0 : α + ⟪w, s⟫_ℝ = 0) : s = -r ∧ ‖r‖ = 1 := by
  have hw : w ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at h1 h0
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  -- the largest and smallest values of the rule on the ball are `α + ‖w‖` and `α - ‖w‖`
  have hunit : ‖‖w‖⁻¹ • w‖ ≤ 1 :=
    le_of_eq (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne'])
  have hunit' : ‖-(‖w‖⁻¹ • w)‖ ≤ 1 := by rwa [norm_neg]
  have hinner : ⟪w, ‖w‖⁻¹ • w⟫_ℝ = ‖w‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hwpos.ne', one_mul]
  have hup := (hrange _ hunit).2
  have hlo := (hrange _ hunit').1
  rw [hinner] at hup
  rw [inner_neg_right, hinner] at hlo
  -- Cauchy and Schwarz
  have cs_r : ⟪w, r⟫_ℝ ≤ ‖w‖ * ‖r‖ := real_inner_le_norm w r
  have cs_s : -(‖w‖ * ‖s‖) ≤ ⟪w, s⟫_ℝ := by
    have h := abs_real_inner_le_norm w s
    linarith [neg_abs_le ⟪w, s⟫_ℝ]
  have hWR : ‖w‖ * ‖r‖ ≤ ‖w‖ := mul_le_of_le_one_right hwpos.le hr
  have hWS : ‖w‖ * ‖s‖ ≤ ‖w‖ := mul_le_of_le_one_right hwpos.le hs
  have ha : ⟪w, r⟫_ℝ = ‖w‖ := by linarith
  have hb : ⟪w, s⟫_ℝ = -‖w‖ := by linarith
  have hW : ‖w‖ = 1 / 2 := by linarith
  have hR : ‖r‖ = 1 := by
    have h : ‖w‖ * ‖r‖ = ‖w‖ * 1 := by linarith
    exact mul_left_cancel₀ hwpos.ne' h
  have hS : ‖s‖ = 1 := by
    have h : ‖w‖ * ‖s‖ = ‖w‖ * 1 := by linarith
    exact mul_left_cancel₀ hwpos.ne' h
  have h2w : ‖(2:ℝ) • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hW]; norm_num
  -- equality in Cauchy and Schwarz: `r = 2 w` and `s = -2 w`
  have hr2 : r = (2:ℝ) • w := by
    have hsq : ‖r - (2:ℝ) • w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w r, ha, hR, h2w, hW]
      norm_num
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq))
  have hs2 : s = -((2:ℝ) • w) := by
    have hsq : ‖s + (2:ℝ) • w‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w s, hb, hS, h2w, hW]
      norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq))
  exact ⟨by rw [hs2, hr2], hR⟩

/-- A yes or no measurement on the unit ball: a straight-line rule `r ↦ α + ⟪w, r⟫` whose
values, read as the chance of yes, stay between 0 and 1 on the whole ball. -/
def IsMeasurement (α : ℝ) (w : E) : Prop :=
  ∀ r : E, ‖r‖ ≤ 1 → 0 ≤ α + ⟪w, r⟫_ℝ ∧ α + ⟪w, r⟫_ℝ ≤ 1

/-- Two states can be told apart with certainty if some yes or no measurement says yes for
sure on the first and no for sure on the second. -/
def Distinguishable (r s : E) : Prop :=
  ∃ (α : ℝ) (w : E), IsMeasurement α w ∧ α + ⟪w, r⟫_ℝ = 1 ∧ α + ⟪w, s⟫_ℝ = 0

/-- Two states of the unit ball can be told apart with certainty exactly when they are
opposite points of the surface. -/
theorem distinguishable_iff (r s : E) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
    Distinguishable r s ↔ s = -r ∧ ‖r‖ = 1 := by
  constructor
  · rintro ⟨α, w, he, h1, h0⟩
    exact distinguishable_iff_opposite r s w α hr hs he h1 h0
  · rintro ⟨rfl, hr1⟩
    refine ⟨1 / 2, (1 / 2 : ℝ) • r, ?_, ?_, ?_⟩
    · intro x hx
      rw [real_inner_smul_left]
      have h := abs_real_inner_le_norm r x
      rw [hr1, one_mul] at h
      have h' := abs_le.1 (h.trans hx)
      constructor <;> linarith [h'.1, h'.2]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hr1]; norm_num
    · rw [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, hr1]; norm_num

/-- **A ball holds exactly one bit.** No three states of the unit ball can be told apart
from one another with certainty. Each would have to be opposite to both of the others. -/
theorem no_three_distinguishable (r₁ r₂ r₃ : E) (h₁ : ‖r₁‖ ≤ 1) (h₂ : ‖r₂‖ ≤ 1)
    (h₃ : ‖r₃‖ ≤ 1) :
    ¬ (Distinguishable r₁ r₂ ∧ Distinguishable r₁ r₃ ∧ Distinguishable r₂ r₃) := by
  rintro ⟨h12, h13, h23⟩
  obtain ⟨e2, n1⟩ := (distinguishable_iff r₁ r₂ h₁ h₂).1 h12
  obtain ⟨e3, -⟩ := (distinguishable_iff r₁ r₃ h₁ h₃).1 h13
  obtain ⟨e3', -⟩ := (distinguishable_iff r₂ r₃ h₂ h₃).1 h23
  have h : -r₁ = r₁ := by
    calc -r₁ = r₃ := e3.symm
      _ = -r₂ := e3'
      _ = r₁ := by rw [e2, neg_neg]
  have hsum : r₁ + r₁ = 0 := by
    have h' : -r₁ + r₁ = 0 := neg_add_cancel r₁
    rwa [h] at h'
  have hz : r₁ = 0 := by
    have h2 : (2:ℝ) • r₁ = 0 := by rw [two_smul]; exact hsum
    rcases smul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · exact h3
  rw [hz, norm_zero] at n1
  exact zero_ne_one n1

/-- **Sanity check.** The unit ball itself has the property asked for in `bit_is_a_ball`:
a nonzero linear rule takes its largest value on the ball at only one point. So the
hypotheses of `bit_is_a_ball` do not contradict each other. -/
theorem closedBall_faces_are_points (f : E →L[ℝ] ℝ) (hf : f ≠ 0)
    (x : E) (hx : x ∈ closedBall (0:E) 1) (y : E) (hy : y ∈ closedBall (0:E) 1)
    (hxmax : ∀ z ∈ closedBall (0:E) 1, f z ≤ f x)
    (hymax : ∀ z ∈ closedBall (0:E) 1, f z ≤ f y) : x = y := by
  by_contra hne
  -- a direction `v` along which `f` grows
  obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
      by_contra h
      exact hf (ContinuousLinearMap.ext fun u => by
        simpa using not_not.1 (not_exists.1 h u))
    rcases lt_or_gt_of_ne hu with h | h
    · exact ⟨-u, by rw [map_neg]; linarith⟩
    · exact ⟨u, h⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hfxy : f x = f y := le_antisymm (hymax x hx) (hxmax y hy)
  -- the midpoint of two different points of the ball lies strictly inside
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior (closedBall (0:E) 1) :=
    strictConvex_closedBall ℝ (0:E) 1 hx hy hne (by norm_num) (by norm_num) (by norm_num)
  rw [interior_closedBall _ one_ne_zero] at hmid
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_ball _ hmid
  -- a small step along `v` stays in the ball and makes `f` larger
  have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y + (ε / (2 * ‖v‖)) • v ∈ closedBall (0:E) 1 := by
    apply ball_subset_closedBall
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
    rw [h]; linarith
  have hle := hxmax _ hz
  have hstep : 0 < ε / (2 * ‖v‖) * f v := mul_pos (by positivity) hv
  simp only [map_add, map_smul, smul_eq_mul] at hle
  rw [← hfxy] at hle
  linarith

/-- **Sanity check, in full.** In a space of finite dimension with at least one direction,
the unit ball meets every hypothesis of `bit_is_a_ball`. So that theorem is not empty.
Finite dimension is used here, and only here, to make the ball compact. -/
theorem unit_ball_satisfies_hypotheses [FiniteDimensional ℝ E] [Nontrivial E] :
    IsCompact (closedBall (0:E) 1) ∧ Convex ℝ (closedBall (0:E) 1) ∧
      (0:E) ∈ interior (closedBall (0:E) 1) ∧
      (closedBall (0:E) 1).extremePoints ℝ ⊆ sphere 0 1 ∧
      ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ closedBall (0:E) 1, ∀ y ∈ closedBall (0:E) 1,
        (∀ z ∈ closedBall (0:E) 1, f z ≤ f x) → (∀ z ∈ closedBall (0:E) 1, f z ≤ f y) →
          x = y := by
  refine ⟨isCompact_closedBall (0:E) 1, convex_closedBall (0:E) 1, ?_, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self one_pos
  · exact StrictConvexSpace.extremePoints_closedBall_eq_sphere.subset
  · exact fun f hf x hx y hy hxm hym => closedBall_faces_are_points f hf x hx y hy hxm hym

end Theory.Ball
