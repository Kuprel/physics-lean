import math.PreparationRules
import math.Symmetries
import math.BitAxioms
import math.ThreeDimensions

/-!
# From affine state symmetries to a round bit and a continuous pole flip

The state set is compact with nonempty interior in finite-dimensional
coordinates. Separating affine questions turn closure under forgotten mixtures
into convexity. Probability Haar measure gives a common fixed point for the
full affine symmetry group. Translation there makes its action linear.

The ball theorem uses transitivity on pure states and the unique sure-yes
condition. The path part of pure-state reachability then gives a continuous orthogonal flip,
excluding dimension one for a nontrivial state space.

The last section shows that the hypotheses can hold. In every dimension from
two up, the closed unit ball meets every hypothesis of `affine_ball`
(`ball_meets_affine_hypotheses`, `ball_affine_example`) and, with its compact
group of reversible changes, every hypothesis of
`BallFromSymmetry.bit_is_a_ball_from_symmetry` (`ball_symmetry_hypotheses`,
`ball_is_a_ball_from_symmetry`). pure-state reachability holds there by `ball_smoothlyTransitive`.
-/

namespace Theory.AffineBit

open Symmetries Set MeasureTheory MeasureTheory.Measure
open scoped Topology

noncomputable section

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V}

/-- The linear parts of the affine symmetries form a representation. -/
def linearPart (S : Set V) : Symmetry S →* (V →L[ℝ] V) where
  toFun g := (chart g.val).1
  map_one' := by ext x; rfl
  map_mul' g h := congrArg Prod.fst (chart_mul g.val h.val)

theorem linearPart_continuous (S : Set V) : Continuous (linearPart S) :=
  (symmetry_chart_embedding S).continuous.fst

/-- Joint continuity, also when both the state and the symmetry move. -/
theorem action_continuous (S : Set V) :
    Continuous (fun p : Symmetry S × V => p.1.val p.2) := by
  simp_rw [apply_eq_chart]
  have h := (symmetry_chart_embedding S).continuous.comp
    (continuous_fst : Continuous (Prod.fst : Symmetry S × V → _))
  exact (h.fst.clm_apply continuous_snd).add h.snd

omit [FiniteDimensional ℝ V] in
theorem maps_states (g : Symmetry S) {x : V} (hx : x ∈ S) : g.val x ∈ S := by
  have h : g.val '' S = S := g.property
  exact h.subset (mem_image_of_mem g.val hx)

/-- Averaging an affine orbit with probability Haar measure commutes with
every symmetry, including its constant part. -/
theorem fixed_state (hS : IsCompact S) (hi : (interior S).Nonempty) (hc : Convex ℝ S) :
    ∃ c ∈ S, ∀ g : Symmetry S, g.val c = c := by
  have := symmetry_topologicalGroup hS hi
  have := symmetry_compactSpace hS hi
  have := FiniteDimensional.completeSpace ℝ V
  borelize ↥(Symmetry S)
  let μ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Symmetry S))
  have : IsProbabilityMeasure μ := ⟨Averaging.haarMeasure_top_univ⟩
  obtain ⟨s, hs⟩ := hi.mono interior_subset
  let f := fun g : Symmetry S => g.val s
  have hf : Continuous f := (action_continuous S).comp (continuous_id.prodMk continuous_const)
  have hint : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, f g ∂μ, hc.integral_mem hS.isClosed
    (Filter.Eventually.of_forall fun g => maps_states g hs) hint, fun h => ?_⟩
  let L := (chart h.val).1
  have he (g) : f (h * g) = L (f g) + (chart h.val).2 := apply_eq_chart h.val (f g)
  rw [apply_eq_chart]
  calc
    _ = ∫ g, (L (f g) + (chart h.val).2) ∂μ := by
      rw [integral_add (L.integrable_comp hint) (integrable_const _),
        L.integral_comp_comm hint, integral_const]
      simp [L]
    _ = ∫ g, f (h * g) ∂μ := by simp_rw [he]
    _ = _ := integral_mul_left_eq_self f h

theorem centered_action {c : V} (hc : ∀ g : Symmetry S, g.val c = c)
    (g : Symmetry S) (x : V) : linearPart S g (x - c) = g.val x - c := by
  have h := hc g
  rw [apply_eq_chart] at h
  rw [apply_eq_chart, map_sub]
  change (chart g.val).1 x - (chart g.val).1 c = _
  apply sub_eq_sub_iff_add_eq_add.mpr
  conv_lhs => rhs; rw [← h]
  abel

theorem centered_invariant {c : V} (hc : ∀ g : Symmetry S, g.val c = c)
    (g : Symmetry S) :
    linearPart S g '' ((fun x => x - c) '' S) ⊆ (fun x => x - c) '' S := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨_, maps_states g hx, (centered_action hc g x).symm⟩

omit [FiniteDimensional ℝ V] in
/-- Translate a yes/no test by adjusting its constant term. -/
theorem unique_translated (hu : BitAxioms.SureYesIsUnique S) (c : V) :
    BitAxioms.SureYesIsUnique ((fun x => x - c) '' S) := by
  intro f b hr hz
  have eq (x : V) : f (x - c) + b = f x + (b - f c) := by rw [map_sub]; ring
  have h := hu f (b - f c) (fun x hx => by
    rw [← eq]
    exact hr _ (mem_image_of_mem _ hx))
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hz
  specialize h ⟨z, hz, by rwa [← eq]⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h₁ h₂
  rw [h x hx y hy (by rwa [← eq]) (by rwa [← eq])]

omit [FiniteDimensional ℝ V] in
/-- The questions distinguish states and their odds are affine. Closure of
the lists of odds under forgotten mixtures therefore makes S convex. -/
theorem convex_from_odds {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S) : Convex ℝ S := by
  have h := (PreparationRules.convex_of_forgetting hmix).affine_preimage e
  rwa [Set.preimage_image_eq _ he] at h

end

open BallFromSymmetry Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Set V}

/-- Transitivity on extreme points, without any topology on the motions. -/
def PureTransitive (S : Set V) : Prop :=
  ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g : Symmetry S, g.val a = b

/-- pure-state reachability includes a continuous path from the identity. -/
def SmoothlyTransitive (S : Set V) : Prop :=
  ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ,
    ∃ g : Symmetry S, Joined 1 g ∧ g.val a = b

theorem SmoothlyTransitive.endpoints (paths : SmoothlyTransitive S) : PureTransitive S :=
  fun a ha b hb => (paths a ha b hb).imp fun _ h => h.2

/-- The coordinates are centered at a fixed point and turn every symmetry
into an orthogonal map. -/
structure Round (S : Set V) (c : V) (r : ℝ)
    (T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) : Prop where
  positive : 0 < r
  fixed : ∀ g : Symmetry S, g.val c = c
  invariant : ∀ (g : Symmetry S) u v,
    inner ℝ (T (linearPart S g u)) (T (linearPart S g v)) = inner ℝ (T u) (T v)
  ball : toCoordinates T c '' S = closedBall 0 r

/-- From a compact affine state space to a Euclidean ball. The linear ball
theorem may choose its own center, so we transport that point back as well. -/
theorem round_of_transitive (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hc : Convex ℝ S) (h4 : PureTransitive S) (hu : BitAxioms.SureYesIsUnique S) :
    ∃ c r T, Round S c r T := by
  have := symmetry_topologicalGroup hS hi
  have := symmetry_compactSpace hS hi
  obtain ⟨p, _, hp⟩ := fixed_state hS hi hc
  let F := toCoordinates (LinearEquiv.refl ℝ V) p
  have hint : (interior (F '' S)).Nonempty := by
    rw [← F.image_interior]
    exact hi.image _
  have trans : ∀ a ∈ (F '' S).extremePoints ℝ, ∀ b ∈ (F '' S).extremePoints ℝ,
      ∃ g : Symmetry S, linearPart S g a = b := by
    intro a ha b hb
    have h := extremePoints_toCoordinates_subset (LinearEquiv.refl ℝ V) p S
    obtain ⟨x, hx, rfl⟩ := h ha
    obtain ⟨y, hy, rfl⟩ := h hb
    obtain ⟨g, hg⟩ := h4 x hx y hy
    exact ⟨g, (centered_action hp g x).trans (by rw [hg]; rfl)⟩
  obtain ⟨B, d, r, hr, hsym, hpos, hinv, hd, hb⟩ :=
    BitAxioms.bit_is_a_ball_from_axioms (linearPart S)
      (fun v => (linearPart_continuous S).clm_apply continuous_const)
      (F '' S) (hS.image F.continuous)
      (convex_toCoordinates (LinearEquiv.refl ℝ V) p hc) hint
      (centered_invariant hp) trans (unique_translated hu p)
  obtain ⟨T, hT⟩ := Averaging.exists_coordinates B hsym hpos
  refine ⟨d + p, r, T, hr, ?_, ?_, ?_⟩
  · intro g
    have a := centered_action hp g (d + p)
    rw [add_sub_cancel_right, hd] at a
    exact (sub_eq_iff_eq_add.mp a.symm)
  · intro g u v
    rw [hT, hT, hinv]
  · refine Eq.trans (congrArg (Set.image (toCoordinates T (d + p))) ?_)
      ((toCoordinates T (d + p)).surjective.image_preimage (closedBall 0 r))
    ext x
    rw [← F.injective.mem_set_image, hb, mem_ofPred_eq, mem_preimage,
      mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      sq_norm_toCoordinates B T hT]
    change B (x - p - d) (x - p - d) ≤ _ ↔ _
    rw [show x - p - d = x - (d + p) by abel]

/-- Affine readings and paths give the hypotheses of the geometric result. -/
theorem affine_ball {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (hS : IsCompact S) (hi : (interior S).Nonempty)
    (h4 : SmoothlyTransitive S) (hu : BitAxioms.SureYesIsUnique S) :
    ∃ c r T, Round S c r T :=
  round_of_transitive hS hi (convex_from_odds e he hmix) h4.endpoints hu

open ThreeDimensions Matrix
open scoped Matrix

local notation "d" => Module.finrank ℝ V
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable {c : V} {r : ℝ}

/-- The surface in the new coordinates is exactly the image of the pure states. -/
theorem Round.pure [Nontrivial V] {T : V ≃ₗ[ℝ] E}
    (h : Round S c r T) :
    toCoordinates T c '' S.extremePoints ℝ = sphere 0 r := by
  have : Nontrivial E := T.injective.nontrivial
  rw [← StrictConvexSpace.extremePoints_closedBall_eq_sphere, ← h.ball]
  exact Subset.antisymm (image_extremePoints_toCoordinates_subset T c S)
    (extremePoints_toCoordinates_subset T c S)

/-- For any unit direction there is a path from the identity to a symmetry
that sends that direction to its negative in the ball coordinates. -/
theorem Round.antipodes [Nontrivial V] {T : V ≃ₗ[ℝ] E}
    (h : Round S c r T) (h4 : SmoothlyTransitive S)
    (u : E) (hu : ‖u‖ = 1) :
    ∃ g : Symmetry S, Joined 1 g ∧ T (linearPart S g (T.symm u)) = -u := by
  have ha : r • u ∈ toCoordinates T c '' S.extremePoints ℝ := by
    rw [h.pure, mem_sphere_zero_iff_norm, norm_smul, hu, mul_one, Real.norm_of_nonneg h.positive.le]
  have hb : -(r • u) ∈ toCoordinates T c '' S.extremePoints ℝ := by
    rw [h.pure, mem_sphere_zero_iff_norm, norm_neg]
    simpa only [h.pure, mem_sphere_zero_iff_norm] using ha
  obtain ⟨x, hx, ex⟩ := ha
  obtain ⟨y, hy, ey⟩ := hb
  obtain ⟨g, path, hg⟩ := h4 x hx y hy
  refine ⟨g, path, ?_⟩
  apply smul_right_injective E h.positive.ne'
  dsimp only
  rw [← map_smul, ← map_smul, ← map_smul, ← ex, toCoordinates_apply,
    LinearEquiv.symm_apply_apply, centered_action h.fixed, hg, smul_neg]
  exact ey

/-- Column j is the image of the jth unit vector. -/
def rotation (T : V ≃ₗ[ℝ] E) (g : Symmetry S) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => T (linearPart S g (T.symm (EuclideanSpace.single j 1))) i

theorem Round.orthogonal {T : V ≃ₗ[ℝ] E}
    (h : Round S c r T) (g : Symmetry S) :
    (rotation T g)ᵀ * rotation T g = 1 := by
  ext i j
  have e := h.invariant g (T.symm (EuclideanSpace.single j 1)) (T.symm (EuclideanSpace.single i 1))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    EuclideanSpace.inner_eq_star_dotProduct] at e
  simpa [Matrix.mul_apply, rotation, dotProduct, Matrix.one_apply,
    EuclideanSpace.inner_single_left, eq_comm] using e

theorem rotation_continuous (T : V ≃ₗ[ℝ] E) (i j : Fin d) :
    Continuous fun g : Symmetry S => rotation T g i j := by
  have ht : Continuous (T : V → E) := T.toLinearMap.continuous_of_finiteDimensional
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (ht.comp
    ((linearPart_continuous S).clm_apply (continuous_const (y :=
      T.symm (EuclideanSpace.single j 1)))))

theorem rotation_one (T : V ≃ₗ[ℝ] E) : rotation T (1 : Symmetry S) = 1 := by
  ext i j
  simp [rotation, Matrix.one_apply]

/-- Express the pure-state reachability path in the coordinates of the ball. The last column
at time one gives the image of the pole used by ThreeDimensions. -/
theorem Round.smooth_flip [Nontrivial V] {T : V ≃ₗ[ℝ] E}
    (h : Round S c r T) (h4 : SmoothlyTransitive S) :
    ∃ R : ℝ → Matrix (Fin d) (Fin d) ℝ,
      (∀ t, (R t)ᵀ * R t = 1) ∧ (∀ i j, Continuous fun t => R t i j) ∧
      R 0 = 1 ∧ (R 1).mulVec (axis d) = -axis d := by
  have hd : 0 < d := Module.finrank_pos
  let j : Fin d := ⟨d - 1, by omega⟩
  have ax : axis d = Pi.single j 1 := by
    funext i
    rw [axis, Pi.single_apply]
    have h : i.val + 1 = d ↔ i = j := by rw [Fin.ext_iff]; unfold j; dsimp; omega
    simp only [h]
  obtain ⟨g, ⟨γ⟩, hg⟩ := h.antipodes h4 (EuclideanSpace.single j 1)
    (by simp)
  refine ⟨fun t => rotation T (γ.extend t), fun _ => h.orthogonal _,
    fun i l => (rotation_continuous T i l).comp γ.continuous_extend, ?_, ?_⟩
  · dsimp only
    rw [γ.extend_zero, rotation_one]
  · dsimp only
    rw [γ.extend_one, ax, Matrix.mulVec_single_one]
    funext i
    change T (linearPart S g (T.symm (EuclideanSpace.single j 1))) i = _
    rw [hg]
    rfl

/-- A nontrivial bit with the affine pure-state reachability paths cannot be a line segment. -/
theorem two_le_of_affine_bit [Nontrivial V] {Q : Type*}
    (e : V →ᵃ[ℝ] PreparationRules.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (hS : IsCompact S) (hi : (interior S).Nonempty)
    (h4 : SmoothlyTransitive S) (hu : BitAxioms.SureYesIsUnique S) :
    2 ≤ Module.finrank ℝ V := by
  obtain ⟨c, r, T, h⟩ := affine_ball e he hmix hS hi h4 hu
  obtain ⟨R, hR, hc, h0, h1⟩ := h.smooth_flip h4
  exact two_le_of_smooth_flip Module.finrank_pos R hR hc h0 h1

end


/-! ## Witnesses: the unit ball meets every hypothesis

In every dimension from two up the closed unit ball, with the group of all its reversible
changes, meets every hypothesis of `affine_ball` and of
`BallFromSymmetry.bit_is_a_ball_from_symmetry`. The paths of pure-state reachability are built from pairs of
mirrors. -/

noncomputable section Witness

open BallFromSymmetry Metric
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The center of the unit ball does not move.** Every reversible change of the closed unit
ball sends the origin to itself. If it sent the origin to `b ≠ 0`, the state that it sends to
the far point `-b / ‖b‖` would have an opposite state sent outside the ball. -/
theorem ball_symmetry_fixes_center (g : Symmetry (closedBall (0 : V) 1)) : g.val 0 = 0 := by
  by_contra hb
  set b := g.val 0 with hbdef
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  set u : V := ‖b‖⁻¹ • b with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbpos.ne']
  have hgS : g.val '' closedBall 0 1 = closedBall 0 1 := g.property
  have hmem : -u ∈ g.val '' closedBall 0 1 := by
    rw [hgS, mem_closedBall_zero_iff, norm_neg, hu]
  obtain ⟨x, hx, hgx⟩ := hmem
  have hx' : -x ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp hx
  have hmid : g.val (-x) = (2 : ℝ) • b - g.val x := by
    rw [apply_eq_chart g.val (-x), apply_eq_chart g.val x, map_neg, hbdef, apply_eq_chart g.val 0,
      map_zero, zero_add]
    module
  have hin := maps_states g hx'
  rw [hmid, hgx, mem_closedBall_zero_iff] at hin
  have heq : (2 : ℝ) • b - -u = (2 + ‖b‖⁻¹) • b := by rw [hudef]; module
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
    inv_mul_cancel₀ hbpos.ne'] at hin
  linarith

/-- On the unit ball the linear part of a reversible change is the change itself. -/
theorem ball_linearPart (g : Symmetry (closedBall (0 : V) 1)) (x : V) :
    linearPart (closedBall (0 : V) 1) g x = g.val x := by
  have h := apply_eq_chart g.val x
  rw [chart_snd, ball_symmetry_fixes_center, add_zero] at h
  exact h.symm

/-- A map that keeps lengths and the origin is a reversible change of the unit ball. -/
def ofIsometry (L : V ≃ₗᵢ[ℝ] V) : Symmetry (closedBall (0 : V) 1) :=
  ⟨L.toLinearEquiv.toAffineEquiv, by
    show _ '' _ = _
    simp⟩

omit [FiniteDimensional ℝ V] in
theorem ofIsometry_apply (L : V ≃ₗᵢ[ℝ] V) (x : V) : (ofIsometry L).val x = L x := rfl

/-- The mirror in the plane at right angles to `v`. -/
def ballMirror (v : V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ v)ᗮ.reflection

omit [FiniteDimensional ℝ V] in
theorem ballMirror_apply (v x : V) :
    ballMirror v x = x - (2 * (⟪v, x⟫ / ‖v‖ ^ 2)) • v := by
  rw [ballMirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton]
  module


omit [FiniteDimensional ℝ V] in
theorem ballMirror_mirror (v x : V) : ballMirror v (ballMirror v x) = x :=
  Submodule.reflection_reflection _ x

/-- The turn made of the mirror at right angles to `v`, then the one at right angles
to `w`. -/
def ballTurn (w v : V) : Symmetry (closedBall (0 : V) 1) :=
  ofIsometry ((ballMirror v).trans (ballMirror w))

omit [FiniteDimensional ℝ V] in
theorem ballTurn_apply (w v x : V) : (ballTurn w v).val x = ballMirror w (ballMirror v x) := rfl

/-- **A turn joined to doing nothing.** Slide the first mirror from `w` to `v` along the
segment between them. If the segment misses the origin, every mirror on the way is defined,
and the turn `ballTurn w v` is joined to doing nothing by a continuous path. -/
theorem joined_ballTurn {w v : V} (hne : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • w + t • v ≠ 0) :
    Joined (1 : Symmetry (closedBall (0 : V) 1)) (ballTurn w v) := by
  let u : unitInterval → V := fun t => (1 - (t : ℝ)) • w + (t : ℝ) • v
  let f : unitInterval → Symmetry (closedBall (0 : V) 1) := fun t => ballTurn w (u t)
  have hu : Continuous u := by fun_prop
  have hn (t : unitInterval) : ‖u t‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t t.2))
  have hf : Continuous f := by
    rw [(symmetry_chart_embedding _).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_clm_apply]
      intro y
      change Continuous fun t => ballMirror w (ballMirror (u t) y)
      simp_rw [ballMirror_apply (u _) y]
      refine (ballMirror w).continuous.comp (continuous_const.sub ?_)
      exact (continuous_const.mul ((hu.inner continuous_const).div (hu.norm.pow 2) hn)).smul hu
    · change Continuous fun t => ballMirror w (ballMirror (u t) 0)
      simp only [map_zero]
      exact continuous_const
  have h0 : f 0 = 1 := by
    refine Subtype.ext (AffineEquiv.ext fun x => ?_)
    change ballMirror w (ballMirror ((1 - ((0 : unitInterval) : ℝ)) • w +
      ((0 : unitInterval) : ℝ) • v) x) = x
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact ballMirror_mirror w x
  have h1 : f 1 = ballTurn w v := by
    change ballTurn w ((1 - ((1 : unitInterval) : ℝ)) • w +
      ((1 : unitInterval) : ℝ) • v) = _
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  exact ⟨{ toFun := f, continuous_toFun := hf, source' := h0, target' := h1 }⟩

omit [FiniteDimensional ℝ V] in
theorem ballMirror_self (v : V) : ballMirror v v = -v :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg v

/-- **pure-state reachability holds for the unit ball.** In two or more dimensions, any point of the unit sphere
is carried to any other by a turn joined to doing nothing. For `b ≠ -a` the turn is
`ballTurn b (a + b)`. For `b = -a` it is `ballTurn c a`, with `c` a unit vector at right
angles to `a`, which exists because there are at least two dimensions. -/
theorem ball_smoothlyTransitive (hV : 2 ≤ Module.finrank ℝ V) :
    SmoothlyTransitive (closedBall (0 : V) 1) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (M := V) (by omega)
  intro a ha b hb
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere] at ha hb
  have na : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have nb : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  by_cases hab : b = -a
  · -- a unit vector at right angles to `a`
    obtain ⟨c, hc⟩ : ∃ c : V, c ∈ (ℝ ∙ a)ᗮ ∧ c ≠ 0 := by
      have h := (ℝ ∙ a).finrank_add_finrank_orthogonal
      have h1 : Module.finrank ℝ (ℝ ∙ a) ≤ 1 :=
        (finrank_span_singleton (ne_zero_of_norm_ne_zero (by rw [na]; exact one_ne_zero))).le
      have hpos : 0 < Module.finrank ℝ (ℝ ∙ a)ᗮ := by omega
      obtain ⟨⟨c, hcm⟩, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      exact ⟨c, hcm, fun h => hc0 (Subtype.ext h)⟩
    have hac : ⟪a, c⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self a) hc.1
    have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
    refine ⟨ballTurn c a, joined_ballTurn fun t _ h => ?_, ?_⟩
    · have e1 := congrArg (fun z => ⟪a, z⟫) h
      have e2 := congrArg (fun z => ⟪c, z⟫) h
      simp only [inner_add_right, inner_smul_right, hac, real_inner_self_eq_norm_sq, na,
        inner_zero_right] at e1 e2
      rw [hca] at e2
      have hc2 : 0 < ‖c‖ ^ 2 := by have := norm_pos_iff.mpr hc.2; positivity
      nlinarith
    · rw [ballTurn_apply, ballMirror_self, map_neg, ballMirror_apply, real_inner_comm, hac,
        zero_div, mul_zero, zero_smul, sub_zero, hab]
  · refine ⟨ballTurn b (a + b), joined_ballTurn fun t ht h => ?_, ?_⟩
    · have h' : b = -(t • a) := by
        rw [eq_neg_iff_add_eq_zero, ← h]; module
      have ht1 : t = 1 := by
        have := congrArg norm h'
        rw [norm_neg, norm_smul, nb, na, mul_one, Real.norm_of_nonneg ht.1] at this
        exact this.symm
      exact hab (by rw [h', ht1, one_smul])
    · have hneg : ballMirror (a + b) a = -b := by
        have := Submodule.reflection_sub (show ‖a‖ = ‖-b‖ by rw [norm_neg, na, nb])
        rwa [sub_neg_eq_add] at this
      rw [ballTurn_apply, hneg, map_neg, ballMirror_self, neg_neg]

omit [FiniteDimensional ℝ V] in
theorem ball_interior : (interior (closedBall (0 : V) 1)).Nonempty := by
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, mem_ball_self one_pos⟩

/-- The odds of the questions `q`, read as `⟪q, x⟫`. They are straight-line in the state and
tell states apart. -/
def innerOdds : V →ᵃ[ℝ] PreparationRules.State V :=
  (LinearMap.pi fun q : V => ((innerSL ℝ q : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ)).toAffineMap

omit [FiniteDimensional ℝ V] in
theorem innerOdds_apply (x q : V) : innerOdds x q = ⟪q, x⟫ := rfl

/-- **The unit ball meets every hypothesis of `affine_ball`**, in every dimension from two
up: odds that tell states apart and follow mixtures, a closed bounded state set with an
interior, pure-state reachability with its continuous paths, and the joint the subspace conditions and exact bit tests input. -/
theorem ball_meets_affine_hypotheses (hV : 2 ≤ Module.finrank ℝ V) :
    Function.Injective (innerOdds : V →ᵃ[ℝ] PreparationRules.State V) ∧
    (∀ a ∈ innerOdds '' closedBall (0 : V) 1, ∀ b ∈ innerOdds '' closedBall (0 : V) 1,
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PreparationRules.forgotten t a b ∈ innerOdds '' closedBall (0 : V) 1) ∧
    IsCompact (closedBall (0 : V) 1) ∧ (interior (closedBall (0 : V) 1)).Nonempty ∧
    SmoothlyTransitive (closedBall (0 : V) 1) ∧
    BitAxioms.SureYesIsUnique (closedBall (0 : V) 1) := by
  refine ⟨fun x y h => ext_inner_left ℝ fun q => ?_, ?_, isCompact_closedBall _ _,
    ball_interior, ball_smoothlyTransitive hV,
    BitAxioms.sureYesIsUnique_of_no_two_best_states _ fun f hf x hx y hy hxm hym =>
      Ball.closedBall_faces_are_points f hf x hx y hy hxm hym⟩
  · exact congrFun h q
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t h0 h1
    refine ⟨t • x + (1 - t) • y, convex_closedBall 0 1 hx hy h0 (by linarith) (by ring), ?_⟩
    rw [PreparationRules.forgotten_eq_combo]
    funext q
    simp only [innerOdds_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_right,
      inner_smul_right]

/-- **`affine_ball` is not empty.** In every dimension from two up it applies to the unit
ball. -/
theorem ball_affine_example (hV : 2 ≤ Module.finrank ℝ V) :
    ∃ c r T, Round (closedBall (0 : V) 1) c r T := by
  obtain ⟨he, hmix, hS, hi, h4, hu⟩ := ball_meets_affine_hypotheses hV
  exact affine_ball innerOdds he hmix hS hi h4 hu

/-- **The unit ball meets every hypothesis of `bit_is_a_ball_from_symmetry`** with its own
group of reversible changes, in every dimension from two up. The group is a compact
topological group, it acts continuously and linearly, it carries any pure state to any
other, and no measurement has two best states. So that theorem, and
`BitAxioms.bit_is_a_ball_from_axioms`, are not empty beyond the segment. -/
theorem ball_symmetry_hypotheses (hV : 2 ≤ Module.finrank ℝ V) :
    IsTopologicalGroup (Symmetry (closedBall (0 : V) 1)) ∧
    CompactSpace (Symmetry (closedBall (0 : V) 1)) ∧
    (∀ v, Continuous fun g : Symmetry (closedBall (0 : V) 1) =>
      linearPart (closedBall (0 : V) 1) g v) ∧
    IsCompact (closedBall (0 : V) 1) ∧ Convex ℝ (closedBall (0 : V) 1) ∧
    (interior (closedBall (0 : V) 1)).Nonempty ∧
    (∀ g, linearPart (closedBall (0 : V) 1) g '' closedBall (0 : V) 1 ⊆ closedBall (0 : V) 1) ∧
    (∀ a ∈ (closedBall (0 : V) 1).extremePoints ℝ, ∀ b ∈ (closedBall (0 : V) 1).extremePoints ℝ,
      ∃ g, linearPart (closedBall (0 : V) 1) g a = b) ∧
    (∀ f : V →L[ℝ] ℝ, f ≠ 0 → ∀ x ∈ closedBall (0 : V) 1, ∀ y ∈ closedBall (0 : V) 1,
      (∀ z ∈ closedBall (0 : V) 1, f z ≤ f x) → (∀ z ∈ closedBall (0 : V) 1, f z ≤ f y) →
        x = y) ∧
    BitAxioms.SureYesIsUnique (closedBall (0 : V) 1) := by
  refine ⟨symmetry_topologicalGroup (isCompact_closedBall _ _) ball_interior,
    symmetry_compactSpace (isCompact_closedBall _ _) ball_interior,
    fun v => (linearPart_continuous _).clm_apply continuous_const, isCompact_closedBall _ _,
    convex_closedBall _ _, ball_interior, ?_, ?_,
    fun f hf x hx y hy hxm hym => Ball.closedBall_faces_are_points f hf x hx y hy hxm hym,
    (ball_meets_affine_hypotheses hV).2.2.2.2.2⟩
  · rintro g _ ⟨x, hx, rfl⟩
    rw [ball_linearPart]
    exact maps_states g hx
  · intro a ha b hb
    obtain ⟨g, -, hg⟩ := ball_smoothlyTransitive hV a ha b hb
    exact ⟨g, by rw [ball_linearPart]; exact hg⟩

/-- **The joined theorem applied in every dimension from two up.** For the unit ball and its
group of reversible changes, `bit_is_a_ball_from_symmetry` gives its dot product, center and
radius. -/
theorem ball_is_a_ball_from_symmetry (hV : 2 ≤ Module.finrank ℝ V) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) (r : ℝ), 0 < r ∧
      (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      (∀ g u v, B (linearPart (closedBall (0 : V) 1) g u)
        (linearPart (closedBall (0 : V) 1) g v) = B u v) ∧
      (∀ g, linearPart (closedBall (0 : V) 1) g c = c) ∧
      closedBall (0 : V) 1 = {s | B (s - c) (s - c) ≤ r ^ 2} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := ball_symmetry_hypotheses hV
  exact bit_is_a_ball_from_symmetry (linearPart _) h3 _ h4 h5 h6 h7 h8 h9

end Witness

end Theory.AffineBit
