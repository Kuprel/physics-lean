import FromAxioms.CausalLorentz
import FromAxioms.Wigner

/-!
# frame symmetry, causal locality and clock-rate reciprocity for a group of changes of frame, for any top speed

This module states the result for a whole group of changes of frame, for any top speed `c`, and
in 3+1 dimensions in the matrix language of `Wigner`.

causal locality with top speed `c` is read as the order `BeforeC c p q`: `q` can be reached from `p` by a
signal slower than `c`. Measuring time in units of length, `(x, t) ↦ (x, c t)`, carries it to
the order `Before` for speed 1 (`beforeC_iff`), so the results for speed 1 apply. Reading causal locality
as this order also assumes that every speed below `c` is possible in every direction (see the
docstring of `FromAxioms.CausalCone`).

`Relativity c G` reads frame symmetry and causal locality for a group `G` of one-to-one maps of all events onto all
events. Each member keeps the order one way: an event that one frame finds reachable by a
signal slower than `c`, the other frame finds so too (causal locality, the same top speed in every frame).
Each member also meets clock-rate reciprocity, an extra input that is not part of frame symmetry or causal locality.
That `G` is a group (frame symmetry, no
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
  causal locality), `one_way_example` (a map that keeps the order one way and keeps clock rates, while its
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

open FromAxioms.CausalCone FromAxioms.CausalAffine FromAxioms.CausalLorentz
open Module Matrix
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Any top speed -/

/-- causal locality with top speed `c`: `q` can be reached from `p` by a signal slower than `c`, that is,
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

/-! ## frame symmetry, causal locality and clock-rate reciprocity for a group of changes of frame -/

/-- **frame symmetry and causal locality for a group of changes of frame, with clock-rate reciprocity.** The changes
of frame are the members of a group `G` of one-to-one maps of all events onto all events.
That they form a group reads frame symmetry: the inverse of a change of frame, and two changes in a row,
are changes of frame, so no frame is preferred. The fields read causal locality with top speed `c`, and
add clock-rate reciprocity, which is not part of frame symmetry or causal locality (`dilation_not_relativity`). -/
structure Relativity (c : ℝ) (G : Subgroup (Equiv.Perm (E × ℝ))) : Prop where
  /-- The top speed is positive. -/
  speed : 0 < c
  /-- causal locality, the same top speed in every frame: if one frame finds that `q` can be reached from
  `p` by a signal slower than `c`, the other frame finds so too. Reading causal locality as this order also
  assumes that every speed below `c` is possible in every direction (see the
  docstring of `FromAxioms.CausalCone`). -/
  influence : ∀ g ∈ G, ∀ p q, BeforeC c p q → BeforeC c (g p) (g q)
  /-- Clock-rate reciprocity, an extra input motivated by frame symmetry (see `ClockReciprocity`): the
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

/-- **Undoing the time stretch.** If the rescaled map `rescale hc g` is `p ↦ f 0 + Λ p` with
`Λ` linear, keeping `‖x‖² - t²` and the direction of time, then `g` is `p ↦ g 0 + Λ' p` with
`Λ'` linear, keeping `‖x‖² - c² t²` (as the product `minkC c`) and the direction of time. -/
theorem poincare_of_rescale {c : ℝ} (hc : c ≠ 0) {g : E × ℝ ≃ E × ℝ}
    {Λ : (E × ℝ) →L[ℝ] (E × ℝ)} (hΛ : ∀ v w, mink (Λ v) (Λ w) = mink v w)
    (ht : 0 < (Λ ((0 : E), (1 : ℝ))).2)
    (hfΛ : ∀ p, rescale hc g p = rescale hc g 0 + Λ p) :
    ∃ Λ' : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (Λ' v) (Λ' w) = minkC c v w) ∧
      0 < (Λ' ((0 : E), (1 : ℝ))).2 ∧ ∀ p, g p = g 0 + Λ' p := by
  have key : ∀ p, g p = stretch c⁻¹ (rescale hc g (stretch c p)) := by
    intro p; rw [rescale_apply, inv_stretch hc, inv_stretch hc]
  refine ⟨(stretch c⁻¹).comp (Λ.comp (stretch c)), fun v w => ?_, ?_, fun p => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, minkC_eq, stretch_inv hc, hΛ]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [stretch_time, map_smul, stretch_apply]
    simp only [Prod.smul_snd, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hc]
    exact ht
  · rw [key p, hfΛ (stretch c p), key 0, map_zero (stretch c), map_add]
    rfl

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
  set f := rescale hc g
  have hf : CausalAuto f := causalAuto_rescale hc h1 h2
  obtain ⟨L, hL⟩ := affine_of_causal hE hf
  obtain ⟨L', hL'⟩ := affine_of_causal hE (causalAuto_rescale (g := g.symm) hc h2 h1)
  have hrf : ClockReciprocity f := by
    calc rate f = rate g := (rate_rescale hc g hL).symm
      _ = rate g.symm := hr
      _ = rate (rescale hc g.symm) := rate_rescale hc g.symm hL'
      _ = rate f.symm := rfl
  obtain ⟨Λ, hΛ, ht, hfΛ⟩ := poincare_of_causal hE hf hrf
  exact poincare_of_rescale hc hΛ ht hfΛ

section General

variable {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))}

/-- **Closure under inverses turns one-way influence into the two-way order.** For a member `g`
of a group that meets `Relativity c`, the inverse is a member too, so `g` keeps the order for
speed `c` both ways; after the time stretch, `g` keeps the order for speed 1 both ways. -/
theorem Relativity.causalAuto (h : Relativity c G) {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) :
    CausalAuto (rescale h.speed.ne' g) :=
  causalAuto_rescale h.speed.ne' (h.influence g hg) (h.influence g⁻¹ (G.inv_mem hg))

/-- **frame symmetry, causal locality and clock-rate reciprocity for a group: every change of frame is a Poincaré map,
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

/-- **In 3+1 dimensions every group that meets frame symmetry, causal locality and clock-rate reciprocity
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

/-- **frame symmetry, causal locality and clock-rate reciprocity in 3+1 dimensions, both ways.** For a top speed
`c > 0`, a group of bijections of spacetime meets `Relativity c` exactly when it is a subgroup
of the Poincaré group for `c`. So the Poincaré group is the largest group of changes of frame
that the readings of frame symmetry and causal locality used here, with clock-rate reciprocity, allow. -/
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
frame symmetry, causal locality and clock-rate reciprocity, read as here, do not single out an orientation of space. -/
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

/-- **Counterexample: a Galilean boost breaks causal locality.** For a top speed `c > 0`, a unit vector `e`
and a velocity `u ≠ 0`, the Galilean boost `(x, t) ↦ (x + u t e, t)` and its inverse keep clock
rates (both are 1), but the boost moves some event inside the light cone of the origin to an
event outside it. So no group that contains it meets `Relativity c`: the Galilean branch that
linear derivations of the Lorentz transformation leave open is excluded by causal locality directly. -/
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
order one way need not consist of Poincaré maps; the group reading of frame symmetry, which puts the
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

/-- The changes of frame that keep the order of causal locality both ways and fix the origin and the event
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
