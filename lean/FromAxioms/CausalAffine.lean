import FromAxioms.CausalCone
import FromAxioms.SignalFrames

/-!
# A causal automorphism is affine

This module proves that a change of frame which keeps the order of causal locality both ways (a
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

namespace FromAxioms.CausalAffine

open FromAxioms.CausalCone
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
(finitely many) dimensions, a bijection of spacetime that keeps the order of causal locality both ways is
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

end FromAxioms.CausalAffine
