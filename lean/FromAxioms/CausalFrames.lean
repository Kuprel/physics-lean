import FromAxioms.Causality
import FromAxioms.Relativity

/-!
# The boosts along one direction meet the one-dimensional relativity principle

`Relativity.lean` works in one space dimension. Its relativity principle `Frames.Relativity`
reads two properties off frame symmetry and adds three assumptions: isotropy (`A_neg`, `C_neg`, `D_neg`),
reciprocity (`inv`) and closure under composition (`comp`). This module derives all of them,
and the constant `K = 1 / c ^ 2` of `Relativity.one_parameter_family`, for the boosts along one
direction inside a group of changes of frame that meets `Causal c` (frame symmetry and causal locality, read as in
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

namespace FromAxioms.CausalFrames

open FromAxioms.CausalCone FromAxioms.CausalAffine FromAxioms.CausalLorentz FromAxioms.Causality
open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## frame symmetry and causal locality without clock-rate reciprocity -/

/-- **frame symmetry and causal locality for a group of changes of frame.** The fields `speed` and `influence` of
`Relativity c`, without clock-rate reciprocity: the changes of frame form a group `G` of
one-to-one maps of all events onto all events (frame symmetry), and each of them keeps the order for top
speed `c` (causal locality, read as in `Relativity c`, which also assumes that every speed below `c` is
possible in every direction). -/
structure Causal (c : ℝ) (G : Subgroup (Equiv.Perm (E × ℝ))) : Prop where
  /-- The top speed is positive. -/
  speed : 0 < c
  /-- causal locality, the same top speed in every frame. -/
  influence : ∀ g ∈ G, ∀ p q, BeforeC c p q → BeforeC c (g p) (g q)

omit [InnerProductSpace ℝ E] in
/-- A group that meets `Relativity c` meets `Causal c`. -/
theorem causal_of_relativity {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))} (h : Relativity c G) :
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
  exact poincare_of_rescale hc hΛ ht hfL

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
`Causal c` (frame symmetry and causal locality), a member of `G` of the form of a boost along the unit vector `e` at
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
(finitely many) dimensions and the group `G` meets `Causal c` (frame symmetry and causal locality), a member of `G` that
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
(frame symmetry and causal locality), and let `e` be a unit vector. Let `F` be a family of changes of frame in the sense
of `Relativity.Frames` such that
* every frame of `F` is a member of `G` that is a boost along `e` with the coefficients of `F`
  (`hreal`),
* `F` has a frame at every velocity at which `G` has a boost along `e` (`hall`), and
* some frame of `F` moves (`hmove`).
Then `F` meets `Frames.Relativity`, including isotropy, reciprocity and closure, which
`Relativity.lean` assumes, and `C v = -(v / c ^ 2) A v`, that is `K = 1 / c ^ 2`. Moreover
every velocity of `F` is below `c`, `A v = gam c v` and `D v = A v`. Besides frame symmetry, causal locality and the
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

/-- **The boosts along one direction of a group that meets frame symmetry and causal locality form a family that meets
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
  causal_of_relativity (relativity_poincareGroup hc)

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

end FromAxioms.CausalFrames
