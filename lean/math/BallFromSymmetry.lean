import Mathlib
import math.Ball
import math.Averaging

/-!
# Step 2 joined: symmetry makes the bit a ball

Step 2 of the page has two halves. Each half has its own file.

* `Averaging.lean`. A compact group of symmetries leaves some dot product unchanged. It also
  leaves some state where it is. That state is the center.
* `Ball.lean`. Take a compact convex set around the origin. Suppose rotations can turn any
  pure state into any other. Suppose also that a yes or no measurement is certain to say yes
  on at most one state. Then the set is a solid ball.

This file joins the two halves into one theorem, `bit_is_a_ball_from_symmetry`. It starts
from the symmetries as they are given. It ends with a dot product `B`, a center `c` and a
radius `r` such that the state space is exactly the set of points within distance `r` of `c`.

## Setting

* `G` is a compact topological group. It is the group of reversible changes.
* `V` is a real vector space of finite dimension. The states live in it. It comes with some
  dot product, but the symmetries need not respect that one. The theorem finds a new dot
  product `B` that they do respect.
* `ρ g` is the linear map by which the change `g` acts on `V`.
* `S` is the state space. It is compact and convex, and it has an inside.

## What is assumed

The theorem starts from the setting above and from these hypotheses.

* `hcont`: `ρ g v` depends continuously on `g`.
* `hS`: every symmetry sends the state space into itself.
* `htrans`: the symmetries can turn any pure state into any other. This is what pure-state reachability says
  about pure states.
* `hface`: a yes or no measurement is certain to say yes on at most one state. This is a
  hypothesis on the shape: the surface of `S` has no flat parts. On the page this comes
  from exact bit tests and the subspace conditions, as `Ball.lean` and `BitAxioms.lean` explain.

## What is not shown

* That the hypotheses follow from the axioms of the page. They are taken as given.
* The dimension of the ball. The theorem says nothing about it. The example at the end of
  this file has dimension one. `AffineBit.ball_symmetry_hypotheses` gives one in every
  dimension from two up, with the compact group of all reversible changes of the unit ball,
  and `AffineBit.ball_is_a_ball_from_symmetry` applies this theorem to it.

## Main results

* `fixed_state_in_interior`: the center lies strictly inside the state space.
* `toCoordinates`: new coordinates. The center moves to the origin, and `B` becomes the
  ordinary dot product.
* `exists_rotation`: in the new coordinates every symmetry keeps all lengths.
* `convex_toCoordinates`, `zero_mem_interior_toCoordinates`,
  `extremePoints_toCoordinates_subset`, `faces_toCoordinates`: each hypothesis of the ball
  theorem survives the change of coordinates.
* `ball_in_coordinates`: the ball theorem of `Ball.lean`, applied in the new coordinates.
* `eq_ball_of_image_eq_closedBall`, `extremePoints_eq_sphere_of_image_eq_closedBall`: the
  ball and its surface, read back in the old coordinates.
* `bit_is_a_ball_from_symmetry`: Step 2 as one statement.
* `pure_states_are_the_surface`: the same statement with one more line. If the space has
  more than one point, the pure states are exactly the surface of the ball.
* `surface_fails_in_a_single_point`: why that extra condition is there.
* `segment_satisfies_hypotheses`, `segment_is_a_ball`: an example that meets every
  hypothesis. So the theorem is not empty. `AffineBit` adds examples in every dimension
  from two up.
-/

namespace Theory.BallFromSymmetry

open Set Metric

noncomputable section

variable {G V E : Type*}

/-! ## The center lies inside -/

/-- A convex body with interior in a nontrivial space has an extreme
point away from any specified point. No group action is needed. -/
theorem extreme_away [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
    {S : Set V} (compact : IsCompact S) (mix : Convex ℝ S) (inside : (interior S).Nonempty)
    (c : V) : ∃ b ∈ S.extremePoints ℝ, b ≠ c := by
  by_contra! h
  have one : S.extremePoints ℝ ⊆ {c} := fun b hb => mem_singleton_iff.mpr (h b hb)
  have sub : S ⊆ {c} := by
    rw [← closure_convexHull_extremePoints compact mix]
    exact closure_minimal (convexHull_min one (convex_singleton c)) isClosed_singleton
  obtain ⟨x,hx⟩ := inside
  have bad := interior_mono sub hx
  rw [interior_singleton] at bad
  exact bad

/-- **The center is not on the boundary.** Take a state `c` that no symmetry moves. Suppose
the symmetries can turn any pure state into any other. Suppose also that a yes or no
measurement is certain to say yes on at most one state. Then `c` lies strictly inside the
state space.

The reason is short. If `c` were on the boundary it would be pure, by
`Ball.frontier_pure_of_faces_points`. Every other pure state is a symmetry applied to `c`,
and that is `c` again. So `c` would be the only pure state. A compact convex set is filled
in by its pure states, so the state space would be the single point `c`. But the state space
has an inside, and a single point has an inside only when it is the whole space. In that
case nothing is on the boundary at all. -/
theorem fixed_state_in_interior [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hface : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y)
    {c : V} (hcS : c ∈ S) (hc : ∀ g, ρ g c = c) : c ∈ interior S := by
  by_contra hcint
  have hcfr : c ∈ frontier S := by
    rw [hcomp.isClosed.frontier_eq]
    exact ⟨hcS, hcint⟩
  -- a boundary state is pure
  have hcext : c ∈ S.extremePoints ℝ :=
    Theory.Ball.frontier_pure_of_faces_points S hconv hcomp.isClosed hint hface hcfr
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- the whole space is one point, and then nothing is on the boundary
    rw [Subsingleton.eq_univ_of_nonempty (s := S) ⟨c, hcS⟩, frontier_univ] at hcfr
    exact (mem_empty_iff_false c).1 hcfr
  · obtain ⟨b,hb,diff⟩ := extreme_away hcomp hconv hint c
    obtain ⟨g,eq⟩ := htrans c hcext b hb
    exact diff (eq.symm.trans (hc g))

/-! ## New coordinates -/

/-- **The change of coordinates.** Move the center `c` to the origin, then apply the linear
change of coordinates `T`. The result can be undone, and both directions are continuous.
Continuity is free here because the dimension is finite. -/
def toCoordinates [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : V ≃ₗ[ℝ] E) (c : V) : V ≃ₜ E where
  toFun s := T (s - c)
  invFun x := T.symm x + c
  left_inv s := by simp
  right_inv x := by simp
  continuous_toFun := by
    have h : Continuous (T : V → E) := T.toLinearMap.continuous_of_finiteDimensional
    exact h.comp (continuous_id.sub continuous_const)
  continuous_invFun := by
    have : FiniteDimensional ℝ E := T.finiteDimensional
    have h : Continuous (T.symm : E → V) := T.symm.toLinearMap.continuous_of_finiteDimensional
    exact h.add continuous_const

/-- The new coordinates of the state `s` are `T (s - c)`. -/
@[simp]
theorem toCoordinates_apply [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) (c s : V) : toCoordinates T c s = T (s - c) :=
  rfl

/-- The change of coordinates respects mixtures. The coordinates of a mixture of two states
are the same mixture of their coordinates. -/
theorem toCoordinates_combo [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) (c : V) {a b : ℝ} (hab : a + b = 1) (s t : V) :
    toCoordinates T c (a • s + b • t) =
      a • toCoordinates T c s + b • toCoordinates T c t := by
  have h : a • s + b • t - c = a • (s - c) + b • (t - c) := by
    have hc : (a + b) • c = c := by rw [hab, one_smul]
    calc a • s + b • t - c = a • s + b • t - (a + b) • c := by rw [hc]
      _ = a • (s - c) + b • (t - c) := by module
  rw [toCoordinates_apply, toCoordinates_apply, toCoordinates_apply, h, map_add, map_smul,
    map_smul]

/-- A convex state space is still convex in the new coordinates. -/
theorem convex_toCoordinates [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) (c : V) {S : Set V} (hconv : Convex ℝ S) :
    Convex ℝ (toCoordinates T c '' S) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
  exact ⟨a • s + b • t, hconv hs ht ha hb hab, toCoordinates_combo T c hab s t⟩

/-- If the center lies inside the state space, then in the new coordinates the origin lies
inside the state space. -/
theorem zero_mem_interior_toCoordinates [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) {c : V} {S : Set V} (hc : c ∈ interior S) :
    (0 : E) ∈ interior (toCoordinates T c '' S) := by
  rw [← (toCoordinates T c).image_interior S]
  exact ⟨c, hc, by rw [toCoordinates_apply, sub_self, map_zero]⟩

/-- A state that is pure in the new coordinates was pure before. If it were a mixture of two
other states, its coordinates would be the same mixture of their coordinates. -/
theorem extremePoints_toCoordinates_subset [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) (c : V) (S : Set V) :
    (toCoordinates T c '' S).extremePoints ℝ ⊆ toCoordinates T c '' S.extremePoints ℝ := by
  intro y hy
  rw [mem_extremePoints] at hy
  obtain ⟨⟨a, haS, rfl⟩, hext⟩ := hy
  refine ⟨a, mem_extremePoints.2 ⟨haS, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩, rfl⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩ := hseg
  have h := hext (toCoordinates T c x₁) (mem_image_of_mem _ hx₁) (toCoordinates T c x₂)
    (mem_image_of_mem _ hx₂)
    ⟨t₁, t₂, ht₁, ht₂, ht, (toCoordinates_combo T c ht x₁ x₂).symm⟩
  exact ⟨(toCoordinates T c).injective h.1, (toCoordinates T c).injective h.2⟩

/-- A state that was pure is still pure in the new coordinates. This is the same argument
run the other way. -/
theorem image_extremePoints_toCoordinates_subset [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) (c : V) (S : Set V) :
    toCoordinates T c '' S.extremePoints ℝ ⊆ (toCoordinates T c '' S).extremePoints ℝ := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_extremePoints] at ha ⊢
  obtain ⟨haS, hext⟩ := ha
  refine ⟨mem_image_of_mem _ haS, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨t₁, t₂, ht₁, ht₂, ht, hseg⟩
  rw [← toCoordinates_combo T c ht] at hseg
  have h := hext x₁ hx₁ x₂ hx₂ ⟨t₁, t₂, ht₁, ht₂, ht, (toCoordinates T c).injective hseg⟩
  exact ⟨by rw [h.1], by rw [h.2]⟩

/-- **Faces stay points.** Suppose a yes or no measurement is certain to say yes on at most
one state. Then the same holds in the new coordinates. A straight-line rule on the
coordinates is a straight-line rule on the states, shifted by a constant, and a constant
shift does not change where the largest value is taken. -/
theorem faces_toCoordinates [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : V ≃ₗ[ℝ] E) (c : V) {S : Set V}
    (hface : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ toCoordinates T c '' S, ∀ y ∈ toCoordinates T c '' S,
      (∀ z ∈ toCoordinates T c '' S, f z ≤ f x) →
        (∀ z ∈ toCoordinates T c '' S, f z ≤ f y) → x = y := by
  rintro f hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hmx hmy
  -- the rule `f` read as a rule on the states
  obtain ⟨g, hg⟩ : ∃ g : V →L[ℝ] ℝ, ∀ v, g v = f (T v) :=
    ⟨f.comp (T.toContinuousLinearEquiv : V →L[ℝ] E), fun _ => rfl⟩
  have hne : g ≠ 0 := by
    rintro rfl
    refine hf (ContinuousLinearMap.ext fun w => ?_)
    have h := hg (T.symm w)
    rw [T.apply_symm_apply] at h
    simpa using h.symm
  have hmax : ∀ u ∈ S, (∀ z ∈ toCoordinates T c '' S, f z ≤ f (toCoordinates T c u)) →
      ∀ z ∈ S, g z ≤ g u := by
    intro u _ hu z hz
    have h := hu (toCoordinates T c z) (mem_image_of_mem _ hz)
    simp only [toCoordinates_apply, map_sub, sub_le_sub_iff_right] at h
    rw [hg, hg]
    exact h
  have hxy : x = y := hface g hne x hx y hy (hmax x hx hmx) (hmax y hy hmy)
  rw [hxy]

/-! ## Symmetries become rotations -/

/-- The symmetry of the inverse group element undoes a symmetry. -/
theorem inverse_undoes [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact DFunLike.congr_fun h v

/-- A symmetry as a linear map that can be undone. Its inverse is the symmetry of the inverse
group element. -/
def symmetryEquiv [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (g : G) : V ≃ₗ[ℝ] V where
  toFun := ρ g
  invFun := ρ g⁻¹
  map_add' u v := map_add (ρ g) u v
  map_smul' a v := map_smul (ρ g) a v
  left_inv v := inverse_undoes ρ g v
  right_inv v := by
    have h := inverse_undoes ρ g⁻¹ v
    rwa [inv_inv] at h

/-- The linear map that can be undone acts exactly as the symmetry does. -/
theorem symmetryEquiv_apply [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (g : G) (v : V) : symmetryEquiv ρ g v = ρ g v :=
  rfl

/-- **Symmetries become rotations.** Let no symmetry change the dot product `B`. Let `T` be
coordinates in which `B` is the dot product of `E`. Then each symmetry `g`, written in these
coordinates, is a map `U` of `E` that is linear, can be undone, and keeps all lengths. Such a
map is a rotation, possibly with a mirror flip. The equation `U (T v) = T (ρ g v)` says that
`U` is the symmetry `g` written in the new coordinates. -/
theorem exists_rotation [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G →* (V →L[ℝ] V)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hinv : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    (T : V ≃ₗ[ℝ] E) (hT : ∀ u v, inner ℝ (T u) (T v) = B u v) (g : G) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ v, U (T v) = T (ρ g v) := by
  have hdot : ∀ x y : E, inner ℝ ((T.symm.trans ((symmetryEquiv ρ g).trans T)) x)
      ((T.symm.trans ((symmetryEquiv ρ g).trans T)) y) = inner ℝ x y := by
    intro x y
    show inner ℝ (T (ρ g (T.symm x))) (T (ρ g (T.symm y))) = inner ℝ x y
    rw [hT, hinv, ← hT, T.apply_symm_apply, T.apply_symm_apply]
  refine ⟨(T.symm.trans ((symmetryEquiv ρ g).trans T)).isometryOfInner hdot, fun v => ?_⟩
  show T (ρ g (T.symm (T v))) = T (ρ g v)
  rw [T.symm_apply_apply]

/-! ## The ball, in the new coordinates and in the old ones -/

/-- **The ball theorem in the new coordinates.** Suppose the dot product `B`, the center `c`
and the coordinates `T` are already in hand. No symmetry changes `B`, no symmetry moves `c`,
`c` lies inside the state space, and `T` turns `B` into the dot product of `E`. Then in the
coordinates `T`, with `c` at the origin, the state space is a solid ball around the origin.

The proof checks the hypotheses of `Ball.bit_is_a_ball_of_transitive` in the new coordinates
and applies it. -/
theorem ball_in_coordinates [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G →* (V →L[ℝ] V)) (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hface : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hinv : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    {c : V} (hc : ∀ g, ρ g c = c) (hcint : c ∈ interior S)
    (T : V ≃ₗ[ℝ] E) (hT : ∀ u v, inner ℝ (T u) (T v) = B u v) :
    ∃ r : ℝ, 0 < r ∧ toCoordinates T c '' S = closedBall 0 r := by
  -- in the new coordinates, rotations can turn any pure state into any other
  have htrans' : ∀ a ∈ (toCoordinates T c '' S).extremePoints ℝ,
      ∀ b ∈ (toCoordinates T c '' S).extremePoints ℝ,
      ∃ U ∈ {U : E ≃ₗᵢ[ℝ] E | ∃ g : G, ∀ v, U (T v) = T (ρ g v)}, U a = b := by
    intro a' ha' b' hb'
    obtain ⟨a, ha, rfl⟩ := extremePoints_toCoordinates_subset T c S ha'
    obtain ⟨b, hb, rfl⟩ := extremePoints_toCoordinates_subset T c S hb'
    obtain ⟨g, hg⟩ := htrans a ha b hb
    obtain ⟨U, hU⟩ := exists_rotation ρ B hinv T hT g
    refine ⟨U, ⟨g, hU⟩, ?_⟩
    rw [toCoordinates_apply, toCoordinates_apply, hU, map_sub (ρ g) a c, hc g, hg]
  -- so the state space is a ball there
  exact Theory.Ball.bit_is_a_ball_of_transitive (toCoordinates T c '' S)
    (hcomp.image (toCoordinates T c).continuous) (convex_toCoordinates T c hconv)
    (zero_mem_interior_toCoordinates T hcint)
    {U : E ≃ₗᵢ[ℝ] E | ∃ g : G, ∀ v, U (T v) = T (ρ g v)} htrans'
    (faces_toCoordinates T c hface)

/-- **Lengths in the new coordinates.** Let `T` turn `B` into the dot product of `E`. Then
the squared length of the coordinates of `s` is the squared distance of `s` from the center
`c`, measured with `B`. -/
theorem sq_norm_toCoordinates [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : V ≃ₗ[ℝ] E) (hT : ∀ u v, inner ℝ (T u) (T v) = B u v)
    (c s : V) : ‖toCoordinates T c s‖ ^ 2 = B (s - c) (s - c) := by
  rw [toCoordinates_apply, ← hT, real_inner_self_eq_norm_sq]

/-- **A ball in the new coordinates is a ball in the old ones.** If the state space is the
ball of radius `r` around the origin in the coordinates `T`, then it is exactly the set of
points within distance `r` of the center `c`, measured with `B`. -/
theorem eq_ball_of_image_eq_closedBall [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : V ≃ₗ[ℝ] E) (hT : ∀ u v, inner ℝ (T u) (T v) = B u v)
    (c : V) (S : Set V) {r : ℝ} (hr : 0 ≤ r)
    (hball : toCoordinates T c '' S = closedBall 0 r) :
    S = {s | B (s - c) (s - c) ≤ r ^ 2} := by
  ext s
  have h1 : s ∈ S ↔ toCoordinates T c s ∈ toCoordinates T c '' S :=
    (toCoordinates T c).injective.mem_set_image.symm
  rw [h1, hball, mem_closedBall_zero_iff, mem_ofPred_eq, ← sq_norm_toCoordinates B T hT c s]
  exact (sq_le_sq₀ (norm_nonneg _) hr).symm

/-- **Its pure states are the surface.** Let the space have more than one point. If the state
space is the ball of radius `r` around the origin in the coordinates `T`, then its pure
states are exactly the points at distance `r` from the center `c`, measured with `B`. The
points of a round ball that are not mixtures of two others are the points of its surface. -/
theorem extremePoints_eq_sphere_of_image_eq_closedBall [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : V ≃ₗ[ℝ] E) (hT : ∀ u v, inner ℝ (T u) (T v) = B u v)
    (c : V) (S : Set V) {r : ℝ} (hr : 0 ≤ r)
    (hball : toCoordinates T c '' S = closedBall 0 r) :
    S.extremePoints ℝ = {s | B (s - c) (s - c) = r ^ 2} := by
  have hE : Nontrivial E := T.injective.nontrivial
  ext s
  have h1 : s ∈ S.extremePoints ℝ ↔
      toCoordinates T c s ∈ (toCoordinates T c '' S).extremePoints ℝ := by
    constructor
    · intro hs
      exact image_extremePoints_toCoordinates_subset T c S (mem_image_of_mem _ hs)
    · intro hs
      obtain ⟨a, ha, hEq⟩ := extremePoints_toCoordinates_subset T c S hs
      rw [← (toCoordinates T c).injective hEq]
      exact ha
  rw [h1, hball, StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm,
    mem_ofPred_eq, ← sq_norm_toCoordinates B T hT c s]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).symm

/-! ## Step 2 as one statement -/

/-- **Step 2: symmetry makes the bit a ball.** Let a compact group of symmetries act
linearly and continuously on a space of finite dimension. Let the state space `S` be compact
and convex with an inside, and let every symmetry send `S` into itself. Suppose the
symmetries can turn any pure state into any other. Suppose also that a yes or no measurement
is certain to say yes on at most one state.

Then there are a dot product `B`, a center `c` and a radius `r > 0` such that:
`B` is symmetric and positive, no symmetry changes `B`, no symmetry moves `c`, and the state
space is exactly the solid ball of radius `r` around `c`, with distance measured by `B`.

One hypothesis is about the shape. `hface`, that no measurement has two best states, says
the surface of `S` has no flat parts: `S` is strictly convex. On the page it is the joint
input of exact bit tests and the subspace conditions, written in their words as `BitAxioms.SureYesIsUnique`. The rest is
derived. The dot product comes from averaging over the group, the center comes from
averaging a state over the group, `fixed_state_in_interior` puts the center inside, and the
roundness comes from `htrans` and `hface` together. -/
theorem bit_is_a_ball_from_symmetry {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hS : ∀ g, ρ g '' S ⊆ S)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hface : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) (r : ℝ), 0 < r ∧
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g u v, B (ρ g u) (ρ g v) = B u v) ∧ (∀ g, ρ g c = c) ∧
      S = {s | B (s - c) (s - c) ≤ r ^ 2} := by
  -- first half: a dot product that no symmetry changes, and a center that no symmetry moves
  obtain ⟨B, hsymm, hpos, hinv⟩ := Theory.Averaging.exists_invariant_inner ρ hcont
  obtain ⟨c, hcS, hc⟩ := Theory.Averaging.exists_fixed_state ρ hcont
    (hint.mono interior_subset) hcomp hconv hS
  -- the center lies inside the state space
  have hcint : c ∈ interior S :=
    fixed_state_in_interior ρ S hcomp hconv hint htrans hface hcS hc
  -- coordinates in which `B` is the ordinary dot product
  obtain ⟨T, hT⟩ := Theory.Averaging.exists_coordinates B hsymm hpos
  -- second half: the ball
  obtain ⟨r, hr, hball⟩ :=
    ball_in_coordinates ρ S hcomp hconv htrans hface B hinv hc hcint T hT
  exact ⟨B, c, r, hr, hsymm, hpos, hinv, hc,
    eq_ball_of_image_eq_closedBall B T hT c S hr.le hball⟩

/-- **Pure states are the surface.** Take the hypotheses of `bit_is_a_ball_from_symmetry`,
and suppose also that the space has more than one point. Then the dot product `B`, the
center `c` and the radius `r` can be chosen so that, besides everything above, the pure
states are exactly the points at distance `r` from the center. The mixed states are the
points strictly inside.

The extra hypothesis is needed. In a space with a single point that point is the only
state. It is pure, and its distance from the center is zero, not `r`. This is
`surface_fails_in_a_single_point` below. -/
theorem pure_states_are_the_surface {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : G →* (V →L[ℝ] V)) (hcont : ∀ v, Continuous fun g => ρ g v)
    (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hS : ∀ g, ρ g '' S ⊆ S)
    (htrans : ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g, ρ g a = b)
    (hface : ∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ z ∈ S, f z ≤ f x) → (∀ z ∈ S, f z ≤ f y) → x = y) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) (r : ℝ), 0 < r ∧
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g u v, B (ρ g u) (ρ g v) = B u v) ∧ (∀ g, ρ g c = c) ∧
      S = {s | B (s - c) (s - c) ≤ r ^ 2} ∧
      S.extremePoints ℝ = {s | B (s - c) (s - c) = r ^ 2} := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := Theory.Averaging.exists_invariant_inner ρ hcont
  obtain ⟨c, hcS, hc⟩ := Theory.Averaging.exists_fixed_state ρ hcont
    (hint.mono interior_subset) hcomp hconv hS
  have hcint : c ∈ interior S :=
    fixed_state_in_interior ρ S hcomp hconv hint htrans hface hcS hc
  obtain ⟨T, hT⟩ := Theory.Averaging.exists_coordinates B hsymm hpos
  obtain ⟨r, hr, hball⟩ :=
    ball_in_coordinates ρ S hcomp hconv htrans hface B hinv hc hcint T hT
  exact ⟨B, c, r, hr, hsymm, hpos, hinv, hc,
    eq_ball_of_image_eq_closedBall B T hT c S hr.le hball,
    extremePoints_eq_sphere_of_image_eq_closedBall B T hT c S hr.le hball⟩

/-- **Why the extra hypothesis.** In a space with a single point the last line of
`pure_states_are_the_surface` fails. Every state is pure there, and its distance from any
center is zero. So the pure states do not lie at any distance `r > 0` from the center. -/
theorem surface_fails_in_a_single_point [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Subsingleton V] (S : Set V) (hne : S.Nonempty) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V)
    {r : ℝ} (hr : 0 < r) :
    ¬ S.extremePoints ℝ ⊆ {s | B (s - c) (s - c) = r ^ 2} := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ S.extremePoints ℝ := by
    rw [Set.extremePoints_eq_self]
    exact hx
  have h0 : B (x - c) (x - c) = 0 := by
    rw [Subsingleton.elim (x - c) 0]
    simp
  have hx'' : B (x - c) (x - c) = r ^ 2 := h hx'
  rw [h0] at hx''
  exact (pow_pos hr 2).ne hx''

/-! ## The hypotheses can hold together -/

/-- The two symmetries of a line: leave it alone, or flip it about the origin. The group is
`{1, -1}`, and its element `u` multiplies every number by `u`. -/
def flipLine : ℤˣ →* (ℝ →L[ℝ] ℝ) where
  toFun u := ((u : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ
  map_one' := by
    refine ContinuousLinearMap.ext fun x => ?_
    show (((1 : ℤˣ) : ℤ) : ℝ) * x = x
    rw [Units.val_one, Int.cast_one, one_mul]
  map_mul' u v := by
    refine ContinuousLinearMap.ext fun x => ?_
    show (((u * v : ℤˣ) : ℤ) : ℝ) * x = ((u : ℤ) : ℝ) * (((v : ℤ) : ℝ) * x)
    rw [Units.val_mul, Int.cast_mul, mul_assoc]

/-- The symmetry `u` multiplies the number `x` by `u`. -/
theorem flipLine_apply (u : ℤˣ) (x : ℝ) : flipLine u x = ((u : ℤ) : ℝ) * x :=
  rfl

/-- **The hypotheses can hold together.** Take the segment from `-1` to `1` on a line, with
its two symmetries. It meets every hypothesis of `bit_is_a_ball_from_symmetry`.
So the theorem is not empty.

This example is the classical bit. The theorem does not rule it out. A segment is a ball of
dimension one. Step 1 of the page rules it out, because the flip cannot be reached smoothly
from doing nothing. -/
theorem segment_satisfies_hypotheses :
    (∀ v : ℝ, Continuous fun g : ℤˣ => flipLine g v) ∧
    IsCompact (closedBall (0:ℝ) 1) ∧ Convex ℝ (closedBall (0:ℝ) 1) ∧
    (interior (closedBall (0:ℝ) 1)).Nonempty ∧
    (∀ g : ℤˣ, flipLine g '' closedBall (0:ℝ) 1 ⊆ closedBall (0:ℝ) 1) ∧
    (∀ a ∈ (closedBall (0:ℝ) 1).extremePoints ℝ, ∀ b ∈ (closedBall (0:ℝ) 1).extremePoints ℝ,
      ∃ g : ℤˣ, flipLine g a = b) ∧
    ∀ f : ℝ →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ closedBall (0:ℝ) 1, ∀ y ∈ closedBall (0:ℝ) 1,
      (∀ z ∈ closedBall (0:ℝ) 1, f z ≤ f x) → (∀ z ∈ closedBall (0:ℝ) 1, f z ≤ f y) →
        x = y := by
  obtain ⟨hcomp, hconv, h0, hext, hface⟩ :=
    Theory.Ball.unit_ball_satisfies_hypotheses (E := ℝ)
  refine ⟨fun v => ?_, hcomp, hconv, ⟨0, h0⟩, ?_, ?_, hface⟩
  · -- the group has two elements, so every map out of it is continuous
    show Continuous fun g : ℤˣ => ((g : ℤ) : ℝ) * v
    exact ((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp
      Units.continuous_val).mul continuous_const
  · -- a flip keeps the distance from the origin
    rintro g _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [flipLine_apply, norm_mul]
    rcases Int.units_eq_one_or g with rfl | rfl <;> simpa using hx
  · -- the pure states are `1` and `-1`, and the flip swaps them
    intro a ha b hb
    have ha' : |a| = 1 := by
      rw [← Real.norm_eq_abs]
      exact mem_sphere_zero_iff_norm.1 (hext ha)
    have hb' : |b| = 1 := by
      rw [← Real.norm_eq_abs]
      exact mem_sphere_zero_iff_norm.1 (hext hb)
    rcases eq_or_eq_neg_of_abs_eq ha' with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hb' with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp [flipLine_apply]⟩
    · exact ⟨-1, by simp [flipLine_apply]⟩
    · exact ⟨1, by simp⟩

/-- **The theorem applied to the segment.** The segment with its two symmetries is a ball in
the sense of `bit_is_a_ball_from_symmetry`. This is a check that the theorem can be used. -/
theorem segment_is_a_ball :
    ∃ (B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (c : ℝ) (r : ℝ), 0 < r ∧
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g u v, B (flipLine g u) (flipLine g v) = B u v) ∧ (∀ g, flipLine g c = c) ∧
      closedBall (0:ℝ) 1 = {s | B (s - c) (s - c) ≤ r ^ 2} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := segment_satisfies_hypotheses
  exact bit_is_a_ball_from_symmetry flipLine h1 (closedBall (0:ℝ) 1) h2 h3 h4 h5 h6 h7

end

end Theory.BallFromSymmetry
