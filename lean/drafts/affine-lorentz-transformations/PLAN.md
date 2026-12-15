# Plan: close `affine-lorentz-transformations` by Zeeman's theorem, with a shorter proof

## Route

Read S2 as Zeeman's order on events: q can be reached from p by a signal slower than the top
speed, that is, q lies strictly inside the future light cone of p,
`Before p q := ‖(q - p).1‖ < (q - p).2` on `E × ℝ` (space E, time; units with c = 1, general c
in M4). S2 alone (a finite top speed) gives only that influence stays inside the closed cone;
this reading also assumes that every speed below the top speed is possible in every direction.
"The same top speed in every frame" says that a change of frame f keeps this relation. Light
signals give the light-like relation `LightBefore`; by Zeeman's Lemma 1 (its key step is
`lightBefore_iff_order` in M1) keeping either relation, with the inverse, gives the same maps.
Read S1 as: changes of frame are one-to-one maps of all events onto all events, and the
inverse of a change of frame is again a change of frame (neither of two observers is
preferred). Together: `CausalAuto f := ∀ p q, Before p q ↔
Before (f p) (f q)` for a bijection `f : E × ℝ ≃ E × ℝ`.

Zeeman (1964) proved, for 3+1 dimensions, that such an f is a translation times a dilation
times an orthochronous Lorentz map; he remarked that this depends on space having more than one
dimension. M3 proves it whenever space has finite dimension at least 2. No linearity,
continuity, homogeneity, isotropy, composition law or one-dimensional reduction is assumed.
The leftover dilation is fixed by one named hypothesis:

* `ClockReciprocity f`: the time that the new frame assigns to one tick of a clock at rest in
  the old frame equals the time that the old frame assigns to one tick of a clock at rest in
  the new frame, `rate f = rate f.symm` with `rate f := (f (0, 1) - f 0).2`. It is an extra
  input motivated by S1, not implied by the group reading of S1: the dilations form a group that
  treats every frame alike and break it (`dilation_not_reciprocal`). It differs from the
  velocity reciprocity of Berzi and Gorini (1969), which they derive rather than assume. Here
  it is the only input besides the readings of S1 and S2 and the dimension bound.

The result is then: every change of frame is `p ↦ Λ p + a` with Λ keeping the interval
`‖x‖² - t²` and the direction of time (orientation of space is not fixed; Zeeman's group has the
reflections too). In 3+1 dimensions the matrix of Λ lies in `Wigner.timeKeeping`.

### Why this has the fewest assumptions

Compared with the present Lean (FrameLines, Relativity, SignalFrames): no homogeneity, no
continuity, no uniformly moving origins, no mirror symmetry (isotropy), no composition law, no
moving frame, no reduction to one space dimension, no separate clock-signal hypothesis. The
clock records of `ClockSignals` and the spanning `SignalRays` become consequences of the order.
Compared with Berzi and Gorini (1969), Gorini (1971) and Lévy-Leblond (1976): those need the
group to be linear (or homogeneous and continuous) and isotropic, and they leave a Galilean
branch that S2 must exclude by an argument in words; here S2 is used directly and no Galilean
branch arises (a Galilean boost does not keep the cone; this is a counterexample in M4).

### How the proof differs from Zeeman's

Zeeman: light rays are intersections of light cones (kept); parallel light rays stay parallel
(proved with projective geometry of quadric surfaces); each light ray is mapped linearly
(translations along parallel families give additivity on the ray, then rational multiples, then
order gives real multiples); parallel equal intervals stay parallel and equal; induction on a
basis of null vectors.

Here:
1. The light-like relation is defined from the order:
   `LightBefore p q ↔ q ≠ p ∧ ¬ Before p q ∧ ∀ z, Before q z → Before p z`.
2. Light rays are intersections of light cones (as in Zeeman).
3. New: the set of events unrelated to every event of a light ray (its "shadow") is the null
   hyperplane that contains it. Two light rays are parallel iff their shadows are equal or
   disjoint. So parallelism is defined from the order, with no projective geometry.
4. New: a parallelogram with two null sides k, u (not parallel) goes to a parallelogram, so
   `f (x + k) - f x` does not change when x moves along null directions other than k. When
   space has at least two dimensions these directions span spacetime, so
   `f (x + k) - f x = f k - f 0` for every null k, and f - f 0 is additive (null vectors span).
   This is exactly where one space dimension fails.
5. New: real scaling comes from the already proved `SignalFrames.affine_of_spanning_signals`
   (an additive map that keeps the future cone is bounded along each timelike ray, so it is
   linear), with D the open future cone and s = 1. No field-automorphism argument is needed.
6. A linear bijection that keeps null vectors satisfies `mink (L v) (L w) = λ * mink v w`
   (test on (±e, 1) for unit spatial e), and λ > 0 because L keeps timelike vectors.
7. Clock reciprocity gives λ = 1, because `rate f = √λ γ` and `rate f.symm = γ / √λ` with
   `γ = (Λ (0, 1)).2 > 0`.

All steps are proved; no cited result is assumed as a named Prop.

## Shared definitions (identical text in every milestone file)

Namespace `FromAxioms.Causality`, variables
`{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]`.

```lean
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
```

Joining: each later file starts with a verbatim copy of the earlier milestone files it needs
(or, while an earlier one is unfinished, takes its interface theorems as hypotheses with exactly
the same names and statements). At install the files become modules `FromAxioms.CausalCone`
(M1), `FromAxioms.CausalAffine` (M2), `FromAxioms.CausalLorentz` (M3), `FromAxioms.Causality`
(M4), `FromAxioms.CausalFrames` (M5, optional), each importing the previous one, and the copies
are deleted. Imports from the built library: `FromAxioms.SignalFrames` (M2),
`FromAxioms.Wigner` (M4), `FromAxioms.Relativity` (M5).

## Milestones

### M1 `CausalCone.lean`: light cones, light rays and shadows (about 4 hours)

Pure geometry of `E × ℝ`; imports Mathlib only.
* `mink_self`, `mink_symm`, `mink` bilinear lemmas; `before_iff`:
  `Before p q ↔ mink (q - p) (q - p) < 0 ∧ 0 < (q - p).2`.
* `null_orth_parallel (hu : mink u u = 0) (hv : mink v v = 0) (h : mink u v = 0) (hu0 : u ≠ 0) :
  ∃ c : ℝ, v = c • u` (equality case of Cauchy-Schwarz, `norm_inner_eq_norm_iff`).
* `nonneg_of_orth_null`: k null and nonzero, `mink w k = 0` gives `0 ≤ mink w w`.
* `mink_null_ne_zero`: two null nonzero vectors that are not parallel have `mink k k' ≠ 0`.
* `lightBefore_iff_order : LightBefore p q ↔ q ≠ p ∧ ¬ Before p q ∧ ∀ z, Before q z → Before p z`.
* `cone_eq : cone p = {z | mink (z - p) (z - p) = 0}`.
* `cone_inter_cone (h : LightBefore p q) : cone p ∩ cone q = line p (q - p)`.
* `shadow_line (hk : mink k k = 0) (hk0 : k ≠ 0) : shadow (line p k) = {z | mink (z - p) k = 0}`.
* `parallel_iff_shadow`: for null nonzero k, k':
  `(∃ c, k' = c • k) ↔ (shadow (line p k) = shadow (line q k') ∨
   Disjoint (shadow (line p k)) (shadow (line q k')))`.
* `null_avoiding_closure {k : E × ℝ} (hE : 2 ≤ finrank ℝ E) (v : E × ℝ) :
  v ∈ AddSubmonoid.closure {u : E × ℝ | mink u u = 0 ∧ u ≠ 0 ∧ ¬ ∃ c : ℝ, u = c • k}`
  (as built in M1: no FiniteDimensional, hk or hk0 arguments). Corollaries
  `null_closure_of_nontrivial [Nontrivial E] (v)` and
  `null_closure (hE : 2 ≤ finrank ℝ E) (v) : v ∈ AddSubmonoid.closure {u | mink u u = 0}`.
* Counterexample `null_avoiding_fails_line`: for E = ℝ and k = (1, 1), every null vector not
  parallel to k is a multiple of (-1, 1), so (1, 1) is not in that closure. This is where one
  space dimension breaks the proof.
* Witness: `(e, 1)` is null and `LightBefore 0 (e, 1)` for unit e.

### M2 `CausalAffine.lean`: a causal automorphism is affine (about 5 hours)

Starts with M1. Imports `FromAxioms.SignalFrames`.
* `lightBefore_map (hf : CausalAuto f) : LightBefore p q ↔ LightBefore (f p) (f q)`
  (from `lightBefore_iff_order` and bijectivity).
* `image_cone`, `image_line (h : LightBefore p q) : f '' line p (q - p) = line (f p) (f q - f p)`.
* `image_shadow : f '' shadow S = shadow (f '' S)`.
* `parallel_map`: for `LightBefore a b`, `LightBefore c d`:
  `(∃ t, d - c = t • (b - a)) ↔ (∃ t, f d - f c = t • (f b - f a))`.
* `parallelogram (hk : LightBefore 0 k) (hu : LightBefore 0 u) (hku : ¬ ∃ c, u = c • k) :
  f (x + u + k) - f (x + u) = f (x + k) - f x`.
* `step_const (hE : 2 ≤ finrank ℝ E) ... : f (x + k) - f x = f k - f 0` for every null k
  (future, then past, then `null_avoiding_closure` by `AddSubmonoid.closure_induction`).
* `additive_of_causal : f (p + q) = f p + f q - f 0` (by `null_closure`).
* `affine_of_causal (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) :
  ∃ L : (E × ℝ) →L[ℝ] (E × ℝ), ∀ p, f p = f 0 + L p` via
  `SignalFrames.affine_of_spanning_signals` with `D = {d | ‖d.1‖ < d.2}`, `s = 1`
  (`span D = ⊤` since (0, 1) ∈ D and (w, ‖w‖ + 1) ∈ D).
* Witness: translations and the identity are `CausalAuto`.
* Counterexample `plane_example` (Zeeman's 1+1 example): E = ℝ, in light coordinates
  u = t + x, w = t - x put `f (u, w) = (u ^ 3, w ^ 3)`; it is a `CausalAuto` and satisfies
  `ClockReciprocity`, but it is not affine. So `hE` is needed.

* Done (as built): also `unrelated_map`, `image_cone`, `lightBefore_shift`, `lightBefore_or_neg`,
  `span_future_cone`, `causalAuto_witness (R : E ≃ₗᵢ[ℝ] E) (hr : 0 < r) (a)` (maps
  `p ↦ r • (R p.1, p.2) + a`), `minkowski_affine_witness`, and the defs `cubeEquiv`,
  `lightCoord`, `planeMap` used by `plane_example`. `step_const` takes `hk : mink k k = 0`.
  `affine_of_causal` has no `[FiniteDimensional ℝ E]` binder: it follows from `hE` by
  `Module.finite_of_finrank_pos`, so M3 should not add it either. `planeMap_light` and
  `plane_step_not_const` show that the conclusion of `step_const` fails when E = ℝ.
  No M2 witness contains a Lorentz boost (that is M3's `lorentz_causalAuto`), so the map boxes
  must not cite M2 as showing that the Lorentz group meets `CausalAuto`.

### M3 `CausalLorentz.lean`: Zeeman's theorem and the unit (about 3 hours)

Starts with M1 and M2 (or takes `affine_of_causal` and `lightBefore_map` as hypotheses).
* `conformal_of_null (L : (E × ℝ) →ₗ[ℝ] (E × ℝ)) (h : ∀ v, mink v v = 0 → mink (L v) (L v) = 0) :
  ∃ lam : ℝ, ∀ v w, mink (L v) (L w) = lam * mink v w`.
* `zeeman (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) :
  ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
  0 < (Λ (0, 1)).2 ∧ ∀ p, f p = f 0 + Real.sqrt lam • Λ p`.
* `future_iff_mink_neg`: two timelike vectors point the same way in time iff their product is
  negative (reverse Cauchy-Schwarz); used for the witness.
* `poincare_of_causal (hE ...) (hf : CausalAuto f) (hr : ClockReciprocity f) :
  ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧ 0 < (Λ (0, 1)).2 ∧
  ∀ p, f p = f 0 + Λ p`.
* Witness `lorentz_causalAuto`: every affine bijection `p ↦ Λ p + a` with Λ keeping `mink` and
  `0 < (Λ (0, 1)).2` is a `CausalAuto` with `ClockReciprocity`.
* Counterexample `dilation_not_reciprocal`: `p ↦ 2 • p` is a `CausalAuto` and is not
  `ClockReciprocity` (rates 2 and 1/2), and no linear map keeping `mink` gives it. So the unit
  condition is needed.
* Done (as built): `zeeman` and `poincare_of_causal` take only `hE` and `hf` (and `hr`), with
  no `[FiniteDimensional ℝ E]` binder. `future_iff_mink_neg {v w} (hv : mink v v < 0)
  (hw : mink w w < 0) : (0 < v.2 ↔ 0 < w.2) ↔ mink v w < 0`. `lorentz_causalAuto (Λ : (E × ℝ)
  →ₗ[ℝ] (E × ℝ)) (hΛ) (ht) (a) (f : E × ℝ ≃ E × ℝ) (hf : ∀ p, f p = Λ p + a)` takes the
  bijection as given, since in infinite dimensions a map keeping `mink` need not be onto.
  Also `mink_time_left`, `mink_time_time`, the boost `boost e` at speed 3/5 with
  `boost_apply`, `boost_neg_boost`, `mink_boost`, the witnesses `boost_witness` and
  `minkowski_lorentz_witness` (a genuine boost in 3+1 meets every hypothesis of
  `poincare_of_causal`), and `plane_not_poincare` (the 1+1 example meets `CausalAuto` and
  `ClockReciprocity` but is not Poincaré). `dilation_not_reciprocal` holds for every E and
  also records `rate f = 2`, `rate f.symm = 1 / 2` and that `f` is not `p ↦ f 0 + Λ p` for any
  `Λ` keeping `mink`. `reflection_witness R` and `minkowski_reflection_witness` show that
  `(x, t) ↦ (R x, t)` for a linear isometry `R` of space (in 3+1, `(x, t) ↦ (-x, t)`, which
  reverses spatial orientation) meets `CausalAuto` and `ClockReciprocity`. Zeeman states the
  conformal step in one sentence ("multiplying f by a scalar if necessary, f leaves Q
  invariant"); `conformal_of_null` proves it.

### M4 `Causality.lean`: S1 and S2 for a group of frame changes, 3+1, any c (about 4 hours)

Starts with M1 to M3 (or takes `poincare_of_causal` and `lorentz_causalAuto` as hypotheses).
Imports `FromAxioms.Wigner`.
* `BeforeC (c : ℝ) p q := ‖(q - p).1‖ < c * (q - p).2`; the time scaling `(x, t) ↦ (x, c t)`
  carries `BeforeC c` to `Before`.
* `structure Relativity (c : ℝ) (G : Subgroup (Equiv.Perm (E × ℝ))) : Prop` with fields
  `speed : 0 < c`, `influence : ∀ g ∈ G, ∀ p q, BeforeC c p q → BeforeC c (g p) (g q)` (S2: the
  same top speed in every frame) and `reciprocity : ∀ g ∈ G, rate g = rate g⁻¹`. Group closure
  under inverses (S1: no frame preferred) turns the one-way influence condition into
  `CausalAuto`.
* `poincare_of_relativity (h : Relativity c G) (g ∈ G)` in dimension at least 2:
  `g p = g 0 + Λ p` with Λ keeping `‖x‖² - c² t²` and the direction of time.
* `poincare_3d`: for `E = EuclideanSpace ℝ (Fin 3)` the matrix of Λ in coordinates (t, x, y, z)
  (with c = 1, or the matrix conjugated by the time scaling) lies in `Wigner.timeKeeping`;
  needs polarization `(∀ p, interval (M *ᵥ p) = interval p) → IsFrame M`.
* Witness `poincare_relativity`: the maps `p ↦ Λ p + a` with Λ in `Wigner.timeKeeping` form a
  subgroup of `Equiv.Perm` that satisfies `Relativity 1`, and it contains a nontrivial boost.
* Counterexamples: `galilean_not_relativity` (a Galilean boost breaks `influence`);
  `one_way_example` (`(x, t) ↦ (x / 2, t)` keeps influence one way and reciprocity, but its
  inverse does not keep influence, so a set of such maps closed under inverses is impossible);
  the dilation group satisfies `speed` and `influence` but not `reciprocity`; the 1+1
  example of M2 shows the dimension hypothesis is needed.
* Done (as built, `Causality.lean`, lines 1 to 1380 are CausalLorentz.lean with the extra
  `import FromAxioms.Wigner`): `BeforeC`, `minkC` (`minkC_self`: `‖x‖² - c² t²`), `stretch`
  (`beforeC_iff`, `minkC_eq`), `rescale`, `causalAuto_rescale`, `rate_rescale`,
  `structure Relativity` (fields `speed`, `influence`, `reciprocity` as planned),
  `Relativity.causalAuto`. The per-map form `poincare_of_speed (hE) (hc : c ≠ 0) (h1) (h2)
  (hr : rate g = rate g.symm)` carries the proof; `poincare_of_relativity` is its corollary and
  uses only closure under inverses. In 3+1: `toCoords`/`ofCoords` (coordinates (t, x, y, z)),
  `interval_toCoords`, `isFrame_of_interval` (polarization), `poincare_3d` (matrix in
  coordinates (c t, x, y, z) is in `Wigner.timeKeeping`), `lorentzPart`, `poincareMap`,
  `poincareGroup (hc : c ≠ 0)`, `relativity_poincareGroup`, `le_poincareGroup`, and
  `relativity_iff (hc : 0 < c) G : Relativity c G ↔ G ≤ poincareGroup hc.ne'`. Witness
  `poincare_relativity` (boost at speed 3c/5, `boostMatrix`). Counterexamples
  `galilean_not_relativity` (every Galilean boost u ≠ 0), `one_way_example` (`halfSpace`, also
  not Poincaré), `dilation_not_relativity` (`dilationGroup`, `doubling`), `plane_relativity`
  (`fixingGroup` in 1+1 meets `Relativity 1` and contains `planeMap`).
* Review fixes (as built): the headlines of `Relativity`, `poincare_of_relativity`,
  `le_poincareGroup` and `relativity_iff` now name clock-rate reciprocity next to S1 and S2;
  the `influence` field and the M4 header repeat that reading S2 as this order assumes every
  speed below c is possible in every direction; the reciprocity wording (here and in the shared
  `ClockReciprocity` docstring of M1 to M4) is "the clock at rest at the origin of either frame
  is found by the other frame to take the same time for one tick"; `dilation_not_relativity`
  also proves that, for c ≠ 0, `doubling` is not a Poincaré map for speed c; new
  `reflectMatrix` (diagonal (1, -1, -1, -1)), `isFrame_reflectMatrix`, `det_reflectMatrix`
  (det = -1) and `reflection_mem_poincareGroup` (the poincareGroup for every c > 0 contains
  `(x, t) ↦ (-x, t)`, with matrix of determinant -1), so the claim that orientation is not
  fixed is proved for `Relativity c`, not only for c = 1 maps.

### M5 (optional) `CausalFrames.lean`: the boosts along x give `Frames.Relativity` (done)

As built (namespace `FromAxioms.Causality`, after a verbatim copy of `Causality.lean`; the
imports are unchanged, since `FromAxioms.Relativity` comes in through `SignalFrames`):
* `Causal c G`: the fields `speed` and `influence` of `Relativity c G`, without clock-rate
  reciprocity; `Relativity.toCausal`; `causal_dilationGroup` (the dilations meet `Causal c` but
  not `Relativity c`, so `Causal` is strictly weaker).
* `exists_orth_ne` and `poincare_of_fixed`: a map that keeps the order for speed `c` both ways
  and fixes the origin and one nonzero place `(y, 0)` is a Poincaré map. This replaces
  clock-rate reciprocity by the fixed place (in Zeeman's form `‖y‖² = λ ‖y‖²`, so `λ = 1`).
* `IsBoostForm e g v A C D`: for `y` orthogonal to `e`,
  `g (s • e + y, t) = ((A * (s - v * t)) • e + y, C * s + D * t)`; `IsBoostAlong` adds `0 < A`.
* `boost_form_eq (hE) (h : Causal c G) (he) (hg) (hb : IsBoostForm ..)`:
  `v ∈ Set.Ioo (-c) c ∧ D = gam c v ∧ C = -(v / c ^ 2) * D ∧ A ^ 2 = D ^ 2`.
* `boost_along_eq (hE) (h : Causal c G) (he : ‖e‖ = 1) (hg : g ∈ G) (hb : IsBoostAlong ..)`:
  `v ∈ Set.Ioo (-c) c ∧ A = gam c v ∧ C = -(v / c ^ 2) * A ∧ D = A`. Helpers
  `boost_along_apply`, `boost_along_inv`, `boost_along_mul`, all with `h : Causal c G`.
* `frames_of_relativity (hE) (h : Causal c G) (he) (F : Relativity.Frames) (hreal) (hall)
  (hmove)`: `F.Relativity ∧ ∀ v ∈ F.Vel, v ∈ Set.Ioo (-c) c ∧ F.A v = gam c v ∧
  F.C v = -(v / c ^ 2) * F.A v ∧ F.D v = F.A v`. `hreal`: every frame of `F` is a boost along
  `e` in `G` with `F`'s coefficients; `hall`: `F` has a frame at every velocity at which `G` has
  a boost along `e`; `hmove`: some frame of `F` moves.
* `boostFrames c e G` (all boosts along `e` in `G`, Einstein's coefficients) and
  `boostFrames_relativity (hE) (h : Causal c G) (he) (hmove : ∃ g ∈ G, ∃ v A C D, v ≠ 0 ∧
  IsBoostAlong e g v A C D)`: `(boostFrames c e G).Relativity ∧ Vel ⊆ Set.Ioo (-c) c`. Here
  `hreal` and `hall` are not hypotheses.
* Witnesses `frames_witness` (Poincaré group in 3+1 meets `Causal c`, x axis,
  `Relativity.lorentz c`) and `boostFrames_poincareGroup` (the Poincaré group has a moving boost
  along x, and `boostFrames c x poincareGroup = Relativity.lorentz c`), built from
  `causal_poincareGroup`, `boostAlongMatrix`, `isFrame_boostAlongMatrix`, `boostAlongMap`,
  `isBoostAlong_boostAlongMap`.
* Counterexamples: `two_speeds_not_relativity` (every hypothesis of `frames_of_relativity` but
  `hall` holds, `hall` fails, the conclusion fails), `bot_not_relativity` (`hmove` needed, also
  for `boostFrames`), `mirrorFrames_not_relativity` (with `IsBoostForm` in place of
  `IsBoostAlong`, the boosts followed by the mirror of x meet the other hypotheses but not
  `Frames.Relativity`, so `0 < A` is needed). `mirror_mem_poincareGroup` shows only that
  `0 < A` is not derived from `Relativity c` (the mirror has `IsBoostForm` with `A = -1`).
* Install: `CausalFrames` imports `FromAxioms.Causality` and the verbatim copy of
  `Causality.lean` (lines 1 to 2133) is deleted. Keep the `local notation "E3"` line of the M5
  part, since the one in `Causality` is local to that file.

## Map after installation

`affine-lorentz-transformations` becomes a proved box citing `Causality:poincare_of_relativity`,
`CausalAffine:affine_of_causal`, `CausalLorentz:zeeman`, `CausalLorentz:poincare_of_causal`.
Its g line names exactly what is still assumed: changes of frame are one-to-one maps of all
events onto all events and their inverses are changes of frame (S1); "q can be reached from p
by a signal slower than the top speed" means q is strictly inside the future light cone of p,
every such speed is possible in every direction, and this is the same in every frame (S2);
clock-rate reciprocity (an extra input motivated by S1, listed as assumed and not as part of
S1) fixes the unit; space has at least two dimensions; spatial orientation is
not fixed (`Causality:reflection_mem_poincareGroup`). In 3+1 it can also cite
`Causality:poincare_3d` and `Causality:relativity_iff`. Headlines copied into the g line must
name clock-rate reciprocity next to S1 and S2, never "from S1 and S2" alone.
`frames` can cite `CausalFrames:frames_of_relativity` or
`CausalFrames:boostFrames_relativity` (not `poincare_of_relativity`, which uses clock-rate
reciprocity). Its g line: isotropy, reciprocity and closure are derived for the boosts along
one direction of a group that meets S1 and S2 (`Causal c`, read as for `affine-lorentz-transformations`, with
every speed below c possible in every direction, but without clock-rate reciprocity) when
space has at least two dimensions, given that a boost keeps every
place coordinate orthogonal to its direction (lengths across the motion are unchanged; this
fixes the unit in place of clock-rate reciprocity), that it keeps the direction of the x axis,
that the group has a boost along x at some nonzero velocity, and (for `frames_of_relativity`)
that the family has a frame at every velocity at which the group has a boost along x (`hall`;
`boostFrames_relativity` has it built in).
`invariant-speed` can cite `CausalFrames:boost_along_eq` and no longer needs the argument in words
that S2 excludes K = 0.

## Sources (checked on Crossref or arXiv)

* E. C. Zeeman, Causality implies the Lorentz group, J. Math. Phys. 5, 490 (1964),
  doi:10.1063/1.1704140. Main theorem; Lemmas 1 to 5 summarized above.
* V. Berzi and V. Gorini, Reciprocity principle and the Lorentz transformations, J. Math. Phys.
  10, 1518 (1969), doi:10.1063/1.1665000. Derives velocity reciprocity from relativity,
  homogeneity and isotropy; contrasted with (not the source of) the clock-rate unit condition.
* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21, 150 (1971),
  doi:10.1007/BF01646749. Linear route, not used.
* J.-M. Lévy-Leblond, One more derivation of the Lorentz transformation, Am. J. Phys. 44, 271
  (1976), doi:10.1119/1.10490. Linear route, not used.
* H.-J. Borchers and G. C. Hegerfeldt, The structure of space-time transformations, Commun.
  Math. Phys. 28, 259 (1972), doi:10.1007/BF01645780. Light-like separation alone suffices.
* A. D. Alexandrov, Mappings of spaces with families of cones and space-time transformations,
  Ann. Mat. Pura Appl. 103, 229 (1975), doi:10.1007/BF02414157. Same, related.
