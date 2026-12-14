import FromAxioms.Setting
import FromAxioms.Symmetries
import FromAxioms.BitAxioms
import FromAxioms.ThreeDimensions

/-!
# From affine state symmetries to a round bit and a continuous pole flip

The state set is compact with nonempty interior in finite-dimensional
coordinates. Separating affine questions turn closure under forgotten mixtures
into convexity. Probability Haar measure gives a common fixed point for the
full affine symmetry group. Translation there makes its action linear.

The ball theorem uses transitivity on pure states and the unique sure-yes
condition. The path part of A4 then gives a continuous orthogonal flip,
excluding dimension one for a nontrivial state space.
-/

namespace FromAxioms.AffineBit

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
  have := FiniteDimensional.complete ℝ V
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
theorem convex_from_odds {Q : Type*} (e : V →ᵃ[ℝ] Setting.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Setting.forgotten t a b ∈ e '' S) : Convex ℝ S := by
  have h := (Setting.convex_of_forgetting hmix).affine_preimage e
  rwa [Set.preimage_image_eq _ he] at h

end

open BallFromSymmetry Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Set V}

/-- A4 includes a continuous path from the identity. -/
def SmoothlyTransitive (S : Set V) : Prop :=
  ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ,
    ∃ g : Symmetry S, Joined 1 g ∧ g.val a = b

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
theorem affine_ball {Q : Type*} (e : V →ᵃ[ℝ] Setting.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Setting.forgotten t a b ∈ e '' S)
    (hS : IsCompact S) (hi : (interior S).Nonempty)
    (h4 : SmoothlyTransitive S) (hu : BitAxioms.SureYesIsUnique S) :
    ∃ c r T, Round S c r T := by
  have := symmetry_topologicalGroup hS hi
  have := symmetry_compactSpace hS hi
  have hc := convex_from_odds e he hmix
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
    obtain ⟨g, _, hg⟩ := h4 x hx y hy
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

/-- Express the A4 path in the coordinates of the ball. The last column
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

/-- A nontrivial bit with the affine A4 paths cannot be a line segment. -/
theorem two_le_of_affine_bit [Nontrivial V] {Q : Type*}
    (e : V →ᵃ[ℝ] Setting.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Setting.forgotten t a b ∈ e '' S)
    (hS : IsCompact S) (hi : (interior S).Nonempty)
    (h4 : SmoothlyTransitive S) (hu : BitAxioms.SureYesIsUnique S) :
    2 ≤ Module.finrank ℝ V := by
  obtain ⟨c, r, T, h⟩ := affine_ball e he hmix hS hi h4 hu
  obtain ⟨R, hR, hc, h0, h1⟩ := h.smooth_flip h4
  exact two_le_of_smooth_flip Module.finrank_pos R hR hc h0 h1

end

end FromAxioms.AffineBit
