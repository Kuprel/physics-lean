# Plan: the `given-light-sheet-regularity` box (how neighboring light rays move)

Status today. `given-light-sheet-regularity` is `k: 'as'` in `map/data-3.js:124`. Its sources are levicivita1927, synge1934 and
misner1973#Chapter 11, its `d` is empty, and its `lean` lists `Raychaudhuri:Deviation`, `Raychaudhuri:ScreenFrame`
and `Raychaudhuri:screenTidal`. It has one direct user, `null-geodesic-focusing`. With it, 14 boxes are downstream: `null-geodesic-focusing`,
`jacobson-einstein-equation`, `light-sheet-entropy-bound`, `bekenstein-bound`, `black-hole-area-entropy`, `planck-scale-physics`, `light-sheet-record-bound`,
`holographic-theory`, `theory-of-everything`, `H`, `information-paradox`, `our-universe`, `bits` and `horizon-bound-equality`.
These are counted with the `d` fields of `map/data-*.js`. The TODO calls them the 9 results resting on it.
TODO items (in the committed `TODO.md`, named by section because line numbers drift): item 6 of "Assumptions
that can be proved"; the `given-light-sheet-regularity` item of "Forces and geometry" and the geodesic item just before it;
audit B7-7 under "Fix what the audits found", Minor, "Horizon fields and thermodynamics"; the "close the
inputs" item under "Derive H from the nine axioms", "Define the claim before choosing a proof"; and the
"Plans being written" entry of "Work in progress and plans", which lists `given-light-sheet-regularity`.

## 0. What the users of the box actually need

Every use goes through one structure, `Raychaudhuri.Deviation J J' K t`: `J` has derivative `J'` and `J'` has
derivative `-K J`. It is a hypothesis of `riccati_of_jacobi`, `raychaudhuri`, `null-geodesic-focusing`,
`expansion_continuous_near`, `true_area_limit`, `jacobson_geometric_half`,
`jacobson_geometric_half_of_riemann` and `GravityLinks.jacobson_from_screen`. Nothing says where `J` and `K`
come from. The Jacobson chain also needs, for every light ray `k ≠ 0` at one point `p`:

* `hdev`: `Deviation (J k) (J' k) (K k) s` for `s` near 0;
* `hdet`, `hpar`: `J k 0` can be inverted, and `J' k 0 (J k 0)⁻¹ = 0` (parallel at `p`);
* `hscreen`: `∃ l e, ScreenFrame k l e ∧ K k 0 = screenTidal Rm k e`, where `Rm` is the Riemann tensor at `p`
  with every index down, and `Ric = ricciOf Rm`.

So the null case is all the users need. That means one null geodesic, a frame carried along it, and two
Jacobi fields that start along the screen with zero covariant rate. The timelike case and conjugate points
are not needed. The plan proves the general geodesic deviation equation, because it costs no more, and
specializes it to the screen of a light ray.

## 1. The route in plain words

Everything happens in one coordinate patch, as in `Curvature.lean`. The metric is a symmetric matrix
`g` of smooth functions on `ℝⁿ` (`Curvature.SmoothFn n`) with a smooth inverse `ginv`. Its connection is
`Curvature.leviCivita (smoothD n) g ginv` and its curvature is `Curvature.curvature`, so every algebraic
fact is already proved: torsion free, compatible, the two sign changes of the lowered Riemann tensor, and
the Ricci tensor as a sum over the lowered one. The new work evaluates these objects along a curve.

1. **Values along a curve (M1).** Evaluating at a point `x` is an algebra map `SmoothFn n → ℝ`. The chain
   rule says that `s ↦ f(γ s)` has derivative `Σ_c γ'^c (∂_c f)(γ s)`. From compatibility comes the product
   rule along a curve: `d/ds g(X, Y) = g(DX, Y) + g(X, DY)`, where `DX = X' + Γ(γ')X`.
2. **Geodesics (M2).** A geodesic obeys `γ'' = -Γ(γ)(γ', γ')`, written as the first-order system
   `γ' = v`, `v' = -Γ(γ)(v, v)`. A parallel field obeys `X' = -Γ(γ)(v) X`. A Jacobi field in first-order
   covariant form is a pair `(ξ, w)` with `ξ' = w - Γ(v)ξ` (so `w = Dξ`) and `w' = -Γ(v)w - R(ξ, v)v`, so
   `D²ξ = -R(ξ, v) v`. Existence: the geodesic, any number of parallel fields and any number of Jacobi pairs
   together solve one autonomous ODE with a smooth right side. Mathlib's Picard-Lindelöf theorem for a C¹
   vector field gives a solution on an open interval. By the product rule, `g(v, v)` and `g(X, Y)` for
   parallel fields stay constant. So a null geodesic stays null and a screen frame stays a screen frame. For
   a Jacobi field, `g(ξ, v)' = g(w, v)` and `g(w, v)' = -R(v, v, ξ, v) = 0`, so `g(ξ, v)` and `g(w, v)` stay
   zero if they start at zero.
3. **Neighboring geodesics (M3).** This is the theorem of Levi-Civita 1927 and Synge 1934. Take a family
   `X(s, λ)` of geodesics that is C³ in both variables. Its separation `ξ = ∂_λ X` and `η = ∂_λ ∂_s X` obey
   the linearized geodesic equation `ξ' = η`, `η' = -(∂_ξ Γ)(v, v) - 2Γ(v, η)`. The mixed partials commute
   by `ContDiffAt.isSymmSndFDerivAt`. Then an algebraic identity, which uses torsion-freeness and the
   definition of `einstein-tensor-conservation`, shows that `(ξ, η + Γ(v)ξ)` is a Jacobi pair. In matrix form the identity is
   `R(u, w) = ∂_u Γ(w) - ∂_w Γ(u) + Γ(u)Γ(w) - Γ(w)Γ(u)` together with `Γ(u)w = Γ(w)u`.
4. **The screen (M4).** Along a null geodesic with tangent `v`, carry a screen `(l, e₀, e₁)` by parallel
   transport. Let `J_ab = g(e_a, ξ_b)` and `J'_ab = g(e_a, w_b)`. By the product rule,
   `J''_ab = g(e_a, Dw_b) = -R(e_a, v, ξ_b, v)`. Write
   `ξ_b = Σ_c J_cb e_c - g(l, ξ_b) v - g(v, ξ_b) l`; this needs only `Mᵀ G M = G₀`, not an inverse of `G`.
   The `v` term drops out because `R(e, v, v, v) = 0`, and the `l` term because `g(v, ξ_b) = 0` (step 2).
   So `J'' = -K J` with `K_ac = R(e_a, v, e_c, v) = screenTidal`, which is `Raychaudhuri.Deviation`. With
   `ξ_b(0) = e_b(0)` and `w_b(0) = 0` we get `J(0) = 1` and `J'(0) = 0`. At `p`, with `g(p) = η`, `K(0)` is
   `screenTidal (Riemann at p) k e(0)`, and the Ricci tensor at `p` is `ricciOf` of it.
5. **The join (M6).** `jacobson_geometric_half_of_riemann` with `hdev`, `hdet`, `hpar` and `hscreen`
   replaced by one hypothesis per light ray: `J k` is the screen matrix of a parallel Jacobi bundle of the
   metric `g` along its null geodesic from `p` in the direction `k`. Existence of such bundles for every
   light ray of every smooth metric is proved (M4). So `given-light-sheet-regularity` stops being an input.
6. **A curved witness (M5).** A plane wave in Kerr-Schild form, `g = η + H n nᵀ` with
   `H = -(x₂² + x₃²)/4` and `n = (1, 1, 0, 0)`. Since `n` is null, its inverse is `η - H m mᵀ` with
   `m = η n`, and `Curvature.first_order_inverse` gives this directly. On the line `x₂ = x₃ = 0`, `g = η`
   and every Christoffel symbol vanishes. So `γ(s) = s k` with `k = (1, 1, 0, 0)` (`LightSheets.ray`) is a
   null geodesic, `e_a = ∂₂, ∂₃` and `l = (1/2, -1/2, 0, 0)` are parallel, and the tidal matrix is the
   identity. The Jacobi fields are `cos s e_b`, which is exactly `Raychaudhuri.example_bundle`, with
   `R(k, k) = 2`.

How this differs from the literature. Wald (Section 3.3) and do Carmo (Chapter 5) derive the deviation
equation without coordinates, from `[∇_X, ∇_Y]` on a two-parameter surface. Here it is the coordinate
identity of step 3, as in Levi-Civita's paper. For null rays, Hawking and Ellis (Section 4.2) and Wald
(Section 9.2) work on the quotient space `k^⊥ / k`. Here an explicit parallel screen is used, and the
quotient is replaced by the proof in step 2 that `g(ξ, k)` stays zero. Existence comes from one
autonomous ODE for the geodesic, the frame and the Jacobi fields together, instead of first solving for
the geodesic and then a linear ODE along it. Mathlib's existence theorem is for autonomous C¹ fields, so
this choice avoids the non-autonomous Picard-Lindelöf bounds. For the deviation identity, the literature's
coordinate computation differentiates the geodesic equation twice; here it is split into the linearized
equation (one chain rule, `hasDerivAt_chrisV`) and a matrix identity with three symmetry facts
(`chrisV_swap` twice and `dChrisV_swap` once), so no four-index sum appears. None of this is a new proof;
these are choices that make the formal route short.

## 2. Published sources (each checked)

* Levi-Civita 1927, "Sur l'écart géodésique", Math. Ann. 97, 291-320, doi:10.1007/BF01447869 (Crossref:
  author Levi-Civita, 1927). The deviation equation for neighboring geodesics. Already `levicivita1927`.
* Synge 1934, "On the Deviation of Geodesics and Null-Geodesics, Particularly in Relation to the Properties
  of Spaces of Constant Curvature and Indefinite Line-Element", Ann. Math. 35, 705, doi:10.2307/1968486
  (Crossref: Synge, 1934). The null case and indefinite metrics. Already `synge1934`.
* Wald 1984, General Relativity, University of Chicago Press, doi:10.7208/chicago/9780226870373.001.0001
  (Crossref: Wald, 1984). The publisher's contents list Section 3.3 "Geodesics" (the geodesic equation in
  coordinates and geodesic deviation) and Section 9.2 "Timelike and Null Geodesic Congruences". Already
  `wald1984`; use `wald1984#Sections 3.3 and 9.2`.
* do Carmo 1992, Riemannian Geometry, Birkhäuser, doi:10.1007/978-1-4757-2201-7 (Crossref). Chapter 2
  "Affine Connections; Riemannian Connections" (doi:10.1007/978-1-4757-2201-7_3, pp. 48-59, checked on
  Crossref): the covariant derivative along a curve, parallel transport, and the product rule
  `d/ds g(X, Y) = g(DX, Y) + g(X, DY)` for a compatible connection (used in M1). Chapter 3
  "Geodesics; Convex Neighborhoods" (doi:10.1007/978-1-4757-2201-7_4, pp. 60-87): the geodesic equation in
  coordinates and existence from the ODE theorem. Chapter 5 "Jacobi Fields"
  (doi:10.1007/978-1-4757-2201-7_6, pp. 110-123): the Jacobi equation and Jacobi fields as variation
  fields of families of geodesics. New entry `docarmo1992`.
* Hawking and Ellis 1973, The Large Scale Structure of Space-Time, CUP, doi:10.1017/CBO9780511524646
  (Crossref). Section 4.2 "Null curves" (contents: 4.1 Timelike curves p. 78, 4.2 Null curves p. 86): the
  screen of a null geodesic and Raychaudhuri's equation for it. Already `hawking1973`.
* For the witness: Griffiths and Podolský 2009, Exact Space-Times in Einstein's General Relativity, CUP,
  doi:10.1017/CBO9780511635397 (Crossref: Griffiths, Podolský, 2009), Chapter 17 "Plane and pp-waves",
  pp. 323-335 (Crossref chapter doi:10.1017/cbo9780511635397.018). The metric form
  `ds² = -dt² + dx² + dy² + dz² + H (dt + dx)²` with `H` quadratic in the transverse coordinates. The box
  text mentions the plane wave, so this is a new entry `griffiths2009`.

`misner1973#Chapter 11` stays as the physics source. `poisson2004#Section 2.4` stays on `null-geodesic-focusing`.

## 3. Milestones

All files go in `lean/FromAxioms/`. Each imports the previous one. M1 imports `FromAxioms.Raychaudhuri` and
`FromAxioms.AntiDeSitter` (for `coord` and `coord_deriv`; `AntiDeSitter` imports `Curvature`). Compile each
finished file once with `leanc.sh --olean` and import it.

### M1 `Along.lean`: values along a curve (about 5 h)

```lean
namespace FromAxioms.Along
open FromAxioms.Curvature Matrix
variable {n : ℕ} (g ginv : Matrix (Fin n) (Fin n) (SmoothFn n))

/-- The value at a point, as an algebra map. -/
noncomputable def evalAt (x : Fin n → ℝ) : SmoothFn n →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ => ℝ) x).comp (SmoothFn n).val

noncomputable def gAt (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := g.map (evalAt x)
def pair (G : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) : ℝ := X ⬝ᵥ (G *ᵥ Y)

/-- `(chris x c) a b` is `Γ^a_{cb}(x)`. -/
noncomputable def chris (x : Fin n → ℝ) (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (leviCivita (smoothD n) g ginv c).map (evalAt x)
/-- `Γ(x)(u) = Σ_c u^c Γ_c(x)`; `chrisV x u *ᵥ w` is `Γ^a_{cb} u^c w^b`. -/
noncomputable def chrisV (x u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := ∑ c, u c • chris g ginv x c
/-- `R(u, w) = Σ u^c w^d R(c, d)`; `riemV x u w *ᵥ z` is `R^a_{bcd} z^b u^c w^d`. -/
noncomputable def riemV (x u w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ c, ∑ d, (u c * w d) • (curvature (smoothD n) (leviCivita (smoothD n) g ginv) c d).map (evalAt x)
/-- The Riemann tensor at `x` with all indices down, `R_{μνρσ}`, in the slot order of `Raychaudhuri`. -/
noncomputable def rmAt (x : Fin n → ℝ) : Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun μ ν ρ σ => evalAt x ((g * curvature (smoothD n) (leviCivita (smoothD n) g ginv) ρ σ) μ ν)
/-- The covariant derivative along a curve with velocity `u` at `x`. -/
noncomputable def covD (x u X X' : Fin n → ℝ) : Fin n → ℝ := X' + chrisV g ginv x u *ᵥ X

theorem chrisV_swap (hg : gᵀ = g) (x u w) : chrisV g ginv x u *ᵥ w = chrisV g ginv x w *ᵥ u
theorem rmAt_swap_left (hg : gᵀ = g) (hinv : g * ginv = 1) (x) (μ ν ρ σ) :
    rmAt g ginv x ν μ ρ σ = -rmAt g ginv x μ ν ρ σ
theorem rmAt_swap_right (x) (μ ν ρ σ) : rmAt g ginv x μ ν σ ρ = -rmAt g ginv x μ ν ρ σ
/-- Lowering the index of riemV gives rmAt. No symmetry of `g` is used: `gAt g x * M.map (evalAt x)` is
`(g * M).map (evalAt x)` because `evalAt x` is an algebra map. -/
theorem pair_riemV (x X u w z) :
    pair (gAt g x) X (riemV g ginv x u w *ᵥ z) = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, X μ * z ν * u ρ * w σ * rmAt g ginv x μ ν ρ σ
/-- The Ricci tensor at a point (used by M5 and M6). -/
noncomputable def ricciAt (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (ricci (smoothD n) (leviCivita (smoothD n) g ginv)).map (evalAt x)
/-- From `Curvature.ricci_eq_sum_lowered`, `ricci b d = Σ a, Σ e, ginv a e * (g * curvature a d) e b`.
With `μ = e`, `ρ = a` the inverse appears as `ginv ρ μ`, so no symmetry of `ginv` (and no `hg`) is needed. -/
theorem ricciAt_eq (hinv : g * ginv = 1) (x) (ν σ) :
    ricciAt g ginv x ν σ = ∑ μ, ∑ ρ, evalAt x (ginv ρ μ) * rmAt g ginv x μ ν ρ σ
/-- The two etas agree: `Curvature.flat` is built from `Forces.eta` (a function), while `Raychaudhuri` and
`Horizon` use `Horizon.eta` (a `Matrix`). Proof: `ext a b; fin_cases a <;> fin_cases b` with
`Curvature.flat_apply`, `AlgHom.commutes`, `Forces.eta_00` to `eta_33` and `Forces.eta_of_ne`. -/
theorem gAt_flat (x : Fin 4 → ℝ) : gAt (flat : Matrix (Fin 4) (Fin 4) (SmoothFn 4)) x = Horizon.eta
theorem hasDerivAt_evalAt (f : SmoothFn n) {γ : ℝ → Fin n → ℝ} {u : Fin n → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ u t) :
    HasDerivAt (fun s => evalAt (γ s) f) (∑ c, u c * evalAt (γ t) (smoothD n c f)) t
/-- The product rule along a curve, from compatibility. -/
theorem hasDerivAt_pair (hg : gᵀ = g) (hinv : g * ginv = 1) {γ X Y : ℝ → Fin n → ℝ} {u X' Y' : Fin n → ℝ}
    {t : ℝ} (hγ : HasDerivAt γ u t) (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => pair (gAt g (γ s)) (X s) (Y s))
      (pair (gAt g (γ t)) (covD g ginv (γ t) u (X t) X') (Y t)
        + pair (gAt g (γ t)) (X t) (covD g ginv (γ t) u (Y t) Y')) t

/-- Witness: the flat metric has no Christoffel symbols. -/
theorem flat_chris (x : Fin 4 → ℝ) (c : Fin 4) :
    chris (flat : Matrix (Fin 4) (Fin 4) (SmoothFn 4)) flat x c = 0
```

Uses: `Curvature.SmoothFn`, `smoothD`, `smoothD_apply`, `smooth_differentiable`, `leviCivita`,
`leviCivita_torsion_free`, `leviCivita_compatible`, `einstein-tensor-conservation`, `curvature_antisymm`,
`lowered_curvature_antisymm`, `smoothD_commuting`, `ricci`, `ricci_eq_sum_lowered`, `flat`,
`flat_mul_flat`, `flat_apply`; `Forces.eta_00` to `eta_33`, `Forces.eta_of_ne`; `Horizon.eta`; Mathlib
`Pi.evalAlgHom`, `HasFDerivAt.comp_hasDerivAt`, `hasDerivAt_pi`, `HasDerivAt.dotProduct`-style sums
(`HasDerivAt.fun_sum`, `HasDerivAt.mul`).

One evaluation map, shared with the `einstein-equation-from-action` plan. `lean/drafts/plans/einstein.md` (its M7 `Lovelock.lean`)
writes `def evalAt (x) (M : M4) : Matrix (Fin 4) (Fin 4) ℝ := fun a b => M a b x`, a matrix-valued map
with the same name and a different type. Keep this plan's scalar algebra map `Along.evalAt` and write
einstein's matrix evaluation as `M.map (evalAt x)`, the pattern of `gAt` here. Then products evaluate by
`Matrix.map_mul` (with `evalAt x` as a ring hom). When this plan is saved in `lean/drafts/plans/`, add the
same note to `einstein.md` M7, so there is one definition whichever file lands first.

### M2 `Geodesic.lean`: geodesics, parallel fields, Jacobi fields, existence (about 6 h)

```lean
namespace FromAxioms.Geodesic
open FromAxioms.Along

structure Geodesic (γ v : ℝ → Fin n → ℝ) (t : ℝ) : Prop where
  velocity : HasDerivAt γ (v t) t
  law : HasDerivAt v (-(chrisV g ginv (γ t) (v t) *ᵥ v t)) t
structure Parallel (γ v X : ℝ → Fin n → ℝ) (t : ℝ) : Prop where
  law : HasDerivAt X (-(chrisV g ginv (γ t) (v t) *ᵥ X t)) t
/-- A Jacobi field in covariant first-order form: `w = Dξ` and `Dw = -R(ξ, v) v`. -/
structure Jacobi (γ v ξ w : ℝ → Fin n → ℝ) (t : ℝ) : Prop where
  velocity : HasDerivAt ξ (w t - chrisV g ginv (γ t) (v t) *ᵥ ξ t) t
  law : HasDerivAt w (-(chrisV g ginv (γ t) (v t) *ᵥ w t) - riemV g ginv (γ t) (ξ t) (v t) *ᵥ v t) t

/-- A null geodesic stays null; more generally `g(v, v)` is constant. -/
theorem speed_const (hg hinv) {ε} (h : ∀ s ∈ Set.Ioo (-ε) ε, Geodesic g ginv γ v s) :
    ∀ s ∈ Set.Ioo (-ε) ε, pair (gAt g (γ s)) (v s) (v s) = pair (gAt g (γ 0)) (v 0) (v 0)
theorem parallel_pair_const (hg hinv) (hgeo : ∀ s ∈ Ioo, Geodesic ..) (hX : ∀ s ∈ Ioo, Parallel .. X s)
    (hY : ∀ s ∈ Ioo, Parallel .. Y s) : ∀ s ∈ Ioo, pair (gAt g (γ s)) (X s) (Y s) = pair (gAt g (γ 0)) (X 0) (Y 0)
/-- A Jacobi field that starts across the ray with no covariant rate along it stays across the ray. -/
theorem jacobi_across (hg hinv) (hgeo : ∀ s ∈ Ioo, Geodesic ..) (hJ : ∀ s ∈ Ioo, Jacobi .. ξ w s)
    (h0 : pair (gAt g (γ 0)) (ξ 0) (v 0) = 0) (h1 : pair (gAt g (γ 0)) (w 0) (v 0) = 0) :
    ∀ s ∈ Set.Ioo (-ε) ε, pair (gAt g (γ s)) (ξ s) (v s) = 0 ∧ pair (gAt g (γ s)) (w s) (v s) = 0

/-- **Geodesics, frames and Jacobi fields exist** (Picard-Lindelöf). -/
theorem exists_bundle (p k : Fin n → ℝ) {m m' : ℕ}   -- only smoothness of the symbols is used
    (F₀ : Fin m → Fin n → ℝ) (ξ₀ w₀ : Fin m' → Fin n → ℝ) :
    ∃ ε > 0, ∃ (γ v : ℝ → Fin n → ℝ) (F : Fin m → ℝ → Fin n → ℝ) (ξ w : Fin m' → ℝ → Fin n → ℝ),
      γ 0 = p ∧ v 0 = k ∧ (∀ i, F i 0 = F₀ i) ∧ (∀ j, ξ j 0 = ξ₀ j ∧ w j 0 = w₀ j) ∧
      ∀ s ∈ Set.Ioo (-ε) ε, Geodesic g ginv γ v s ∧ (∀ i, Parallel g ginv γ v (F i) s) ∧
        ∀ j, Jacobi g ginv γ v (ξ j) (w j) s
theorem exists_geodesic (p k) : ∃ ε > 0, ∃ γ v, γ 0 = p ∧ v 0 = k ∧ ∀ s ∈ Set.Ioo (-ε) ε, Geodesic g ginv γ v s

/-- Witness: in flat spacetime straight lines are geodesics (Newton's first law), constant fields are
parallel, and constant fields are Jacobi fields. -/
theorem flat_line (p k : Fin 4 → ℝ) (t : ℝ) : Geodesic flat flat (fun s => p + s • k) (fun _ => k) t
theorem flat_parallel (X₀) (t) : Parallel flat flat (fun s => p + s • k) (fun _ => k) (fun _ => X₀) t
theorem flat_jacobi (ξ₀) (t) : Jacobi flat flat (fun s => p + s • k) (fun _ => k) (fun _ => ξ₀) (fun _ => 0) t
```

Existence proof: the state is `z : Fin (2 + m + 2 m') → Fin n → ℝ` (a complete normed space). The field is
`z ↦ (z 1, -Γ(z 0)(z 1, z 1), -Γ(z 0)(z 1) Fᵢ, wⱼ - Γ(z 0)(z 1) ξⱼ, -Γ(z 0)(z 1) wⱼ - R(z 0)(ξⱼ, z 1) z 1)`.
It is `ContDiff ℝ ∞` because each entry of `Γ` and `R` is an element of `SmoothFn n` composed with the
projection `z ↦ z 0`, and the rest is polynomial. So `ContDiffAt ℝ 1`, and
`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀` (Mathlib
`Analysis/ODE/ExistUnique.lean`) gives `α` with `α 0 = z₀` and `HasDerivAt α (F (α t)) t` on
`Ioo (-ε) ε`. Split the components with `hasDerivAt_pi`. The constancy proofs use `hasDerivAt_pair` and
`IsOpen.is_const_of_deriv_eq_zero` on `Ioo`. Uniqueness (`ODE_solution_unique_of_eventually` with
`ContDiffAt.exists_lipschitzOnWith`) is optional; no user needs it.

Uses: M1; `Curvature.smooth_contDiff`, `lowered_curvature_antisymm` (through `rmAt_swap_left`, for
`R(v, v, ξ, v) = 0`); Mathlib Picard-Lindelöf as above.

### M3 `Jacobi.lean`: neighboring geodesics obey the Jacobi equation (about 9 h)

```lean
namespace FromAxioms.Jacobi
/-- `∂_u Γ(x)(w) = Σ_c Σ_d u^d w^c (∂_d Γ_c)(x)`. -/
noncomputable def dChrisV (x u w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ c, ∑ d, (u d * w c) • (leviCivita (smoothD n) g ginv c).map (fun f => evalAt x (smoothD n d f))
/-- The derivatives of torsion-free symbols are symmetric in their lower indices:
`(∂_u Γ)(w) z = (∂_u Γ)(z) w`. From `leviCivita_torsion_free` (entrywise `Γ_c a b = Γ_b a c`) and
applying `smoothD n d` to both sides. This is not a case of `chrisV_swap`. -/
theorem dChrisV_swap (hg : gᵀ = g) (x u w z) : dChrisV g ginv x u w *ᵥ z = dChrisV g ginv x u z *ᵥ w
/-- The chain rule for `Γ` along a curve. From `hasDerivAt_evalAt` entrywise and `HasDerivAt.fun_sum`. -/
theorem hasDerivAt_chrisV {γ w : ℝ → Fin n → ℝ} {u w' : Fin n → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ u t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => chrisV g ginv (γ s) (w s))
      (dChrisV g ginv (γ t) u (w t) + chrisV g ginv (γ t) w') t
theorem riemV_eq (x u w) : riemV g ginv x u w
    = dChrisV g ginv x u w - dChrisV g ginv x w u + chrisV g ginv x u * chrisV g ginv x w
      - chrisV g ginv x w * chrisV g ginv x u
/-- The linearized geodesic equation. -/
structure Linearized (γ v ξ η : ℝ → Fin n → ℝ) (t : ℝ) : Prop where
  velocity : HasDerivAt ξ (η t) t
  law : HasDerivAt η (-(dChrisV g ginv (γ t) (ξ t) (v t) *ᵥ v t)
    - (2 : ℝ) • (chrisV g ginv (γ t) (v t) *ᵥ η t)) t
/-- **The deviation equation in coordinates** (Levi-Civita 1927). -/
theorem jacobi_of_linearized (hg : gᵀ = g) (hgeo : Geodesic g ginv γ v t) (h : Linearized g ginv γ v ξ η t) :
    Jacobi g ginv γ v ξ (fun s => η s + chrisV g ginv (γ s) (v s) *ᵥ ξ s) t
theorem linearized_of_jacobi (hg) (hgeo) (h : Jacobi g ginv γ v ξ w t) :
    Linearized g ginv γ v ξ (fun s => w s - chrisV g ginv (γ s) (v s) *ᵥ ξ s) t
/-- **Neighboring geodesics separate by a Jacobi field.** -/
theorem jacobi_of_family (hg : gᵀ = g) {X : ℝ × ℝ → Fin n → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hX : ContDiffOn ℝ 3 X U)
    (hgeo : ∀ q ∈ U, Geodesic g ginv (fun s => X (s, q.2)) (fun s => fderiv ℝ X (s, q.2) (1, 0)) q.1)
    {t : ℝ} (ht : (t, 0) ∈ U) :
    Jacobi g ginv (fun s => X (s, 0)) (fun s => fderiv ℝ X (s, 0) (1, 0))
      (fun s => fderiv ℝ X (s, 0) (0, 1))
      (fun s => fderiv ℝ (fun q => fderiv ℝ X q (1, 0)) (s, 0) (0, 1)
        + chrisV g ginv (X (s, 0)) (fderiv ℝ X (s, 0) (1, 0)) *ᵥ fderiv ℝ X (s, 0) (0, 1)) t
/-- Witness: the flat family of parallel lines `p + s k + λ e`. -/
theorem flat_family (p k e : Fin 4 → ℝ) : (hypotheses of jacobi_of_family for X (s, λ) = p + s • k + λ • e, U = univ)
```

Proof of `jacobi_of_linearized`. Write `Γ(u)` for `chrisV (γ t) u` and `∂_u Γ(w)` for `dChrisV (γ t) u w`.
The candidate is `w = η + Γ(v)ξ`. Its first law `ξ' = w - Γ(v)ξ` is `ξ' = η`. By `hasDerivAt_chrisV` and
`v' = -Γ(v)v`,
`w' = η' + ∂_vΓ(v)ξ - Γ(Γ(v)v)ξ + Γ(v)η = -∂_ξΓ(v)v - Γ(v)η + ∂_vΓ(v)ξ - Γ(Γ(v)v)ξ`.
The target is `-Γ(v)w - R(ξ, v)v = -Γ(v)η - Γ(v)Γ(v)ξ - R(ξ, v)v` with, by `riemV_eq`,
`R(ξ, v)v = ∂_ξΓ(v)v - ∂_vΓ(ξ)v + Γ(ξ)Γ(v)v - Γ(v)Γ(ξ)v`. The two agree after three rewrites:
`∂_vΓ(ξ)v = ∂_vΓ(v)ξ` (`dChrisV_swap`), `Γ(v)Γ(ξ)v = Γ(v)Γ(v)ξ` and `Γ(ξ)(Γ(v)v) = Γ(Γ(v)v)ξ`
(`chrisV_swap`, twice). The `η` terms cancel (`-2 + 1`). The rest is `abel` on vectors. `linearized_of_jacobi`
is the same computation read backwards. Proof of `jacobi_of_family`: `IsSymmSndFDerivAt`
from `ContDiffAt.isSymmSndFDerivAt` (with `minSmoothness ℝ 2 ≤ 3`) gives `∂_s ∂_λ X = ∂_λ ∂_s X` and
`∂_s ∂_λ V = ∂_λ ∂_s V` for `V = ∂_s X`. Differentiate `∂_s V(s, λ) = -Γ(X)(V, V)` in `λ` with the chain
rule. Then apply `jacobi_of_linearized`.

Uses: M1, M2; `Curvature.leviCivita_torsion_free`, `smoothD`; Mathlib `ContDiffAt.isSymmSndFDerivAt`
(`Analysis/Calculus/FDeriv/Symmetric.lean:533`); the same pattern as `Curvature.smoothD_commuting`.
Estimate: `riemV_eq`, `dChrisV_swap` and `hasDerivAt_chrisV` about 3 h; the linearized algebra about 2 h;
`jacobi_of_family` (fderiv on `ℝ × ℝ` with C³ and two uses of symmetric mixed partials, for `X` and for
`V = ∂_s X`) about 4 h.

### M4 `ScreenBundle.lean`: the screen of a light ray, and `Deviation` as a theorem (about 5 h)

```lean
namespace FromAxioms.ScreenBundle
open FromAxioms.Raychaudhuri FromAxioms.Horizon
/-- A screen for `k` in the metric `G` (`Raychaudhuri.ScreenFrame` is the case `G = eta`). -/
structure ScreenFrameG (G : Matrix (Fin 4) (Fin 4) ℝ) (k l : Fin 4 → ℝ) (e : Fin 2 → Fin 4 → ℝ) : Prop where
  kk : pair G k k = 0
  ll : pair G l l = 0
  kl : pair G k l = -1
  ke : ∀ a, pair G k (e a) = 0
  le : ∀ a, pair G l (e a) = 0
  ee : ∀ a b, pair G (e a) (e b) = if a = b then 1 else 0
theorem screenFrameG_eta : ScreenFrameG eta k l e ↔ ScreenFrame k l e        -- mdot = pair eta
theorem ScreenFrameG.decompose (hG : Gᵀ = G) (h : ScreenFrameG G k l e) (x : Fin 4 → ℝ) :
    x = ∑ a, pair G (e a) x • e a - pair G l x • k - pair G k x • l
noncomputable def screenMatrix (G) (e ξ : Fin 2 → Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => pair G (e a) (ξ b)

/-- **Geodesic deviation on the screen of a light ray.** -/
theorem deviation_of_jacobi (g ginv : Matrix (Fin 4) (Fin 4) (SmoothFn 4)) (hg hinv) {ε} {γ v l} {e ξ w : Fin 2 → ℝ → Fin 4 → ℝ}
    (hgeo : ∀ s ∈ Set.Ioo (-ε) ε, Geodesic g ginv γ v s) (hl : ∀ s ∈ Ioo, Parallel g ginv γ v l s)
    (he : ∀ a, ∀ s ∈ Ioo, Parallel g ginv γ v (e a) s) (hJ : ∀ b, ∀ s ∈ Ioo, Jacobi g ginv γ v (ξ b) (w b) s)
    (h0 : ScreenFrameG (gAt g (γ 0)) (v 0) (l 0) (fun a => e a 0))
    (hξ : ∀ b, pair (gAt g (γ 0)) (ξ b 0) (v 0) = 0) (hw : ∀ b, pair (gAt g (γ 0)) (w b 0) (v 0) = 0) :
    ∀ s ∈ Set.Ioo (-ε) ε, Deviation
      (fun s => screenMatrix (gAt g (γ s)) (fun a => e a s) (fun b => ξ b s))
      (fun s => screenMatrix (gAt g (γ s)) (fun a => e a s) (fun b => w b s))
      (fun s => screenTidal (rmAt g ginv (γ s)) (v s) (fun a => e a s)) s

/-- A parallel Jacobi bundle of the metric along its light ray from `p` in the direction `k`. -/
def ScreenBundle (g ginv) (p k : Fin 4 → ℝ) (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ ε > 0, ∃ (γ v l : ℝ → Fin 4 → ℝ) (e ξ w : Fin 2 → ℝ → Fin 4 → ℝ),
    γ 0 = p ∧ v 0 = k ∧ ScreenFrameG (gAt g p) k (l 0) (fun a => e a 0) ∧
    (∀ b, ξ b 0 = e b 0 ∧ w b 0 = 0) ∧
    ∀ s ∈ Set.Ioo (-ε) ε, Geodesic g ginv γ v s ∧ Parallel g ginv γ v l s ∧
      (∀ a, Parallel g ginv γ v (e a) s) ∧ (∀ b, Jacobi g ginv γ v (ξ b) (w b) s) ∧
      J s = screenMatrix (gAt g (γ s)) (fun a => e a s) (fun b => ξ b s) ∧
      J' s = screenMatrix (gAt g (γ s)) (fun a => e a s) (fun b => w b s) ∧
      K s = screenTidal (rmAt g ginv (γ s)) (v s) (fun a => e a s)

/-- Its proof goes through `deviation_of_jacobi`, `parallel_pair_const`, `speed_const`, `jacobi_across`
and `rmAt_swap_left`, all of which use `hg` and `hinv`. -/
theorem ScreenBundle.deviation (hg : gᵀ = g) (hinv : g * ginv = 1) (h : ScreenBundle g ginv p k J J' K) :
    ∀ᶠ s in 𝓝 0, Deviation J J' K s
/-- Only `hp` is used: `screenFrameG_eta` turns the frame at `p` into a `ScreenFrame`. -/
theorem ScreenBundle.start (hp : gAt g p = eta) (h : ScreenBundle g ginv p k J J' K) :
    J 0 = 1 ∧ deformation J J' 0 = 0 ∧ ∃ l e, ScreenFrame k l e ∧ K 0 = screenTidal (rmAt g ginv p) k e
/-- Every light ray of every smooth metric has such a bundle. Uses `exists_screenFrame`, `screenFrameG_eta`
(through `hp`) and `exists_bundle`; neither `hg` nor `hinv` is needed. -/
theorem exists_screenBundle (hp : gAt g p = eta) {k} (hk : IsLightRay k) (h0 : k ≠ 0) :
    ∃ J J' K, ScreenBundle g ginv p k J J' K
/-- Real neighboring rays: a C³ two-parameter family of geodesics, parallel at `p`, gives a screen bundle. -/
theorem screenBundle_of_family ... (from M3 `jacobi_of_family` twice)
/-- Witness: flat spacetime, `J = 1`, `J' = 0`, `K = 0`. The frame condition at `p` uses `gAt_flat`. -/
theorem flat_screenBundle (hk : IsLightRay k) (h0 : k ≠ 0) :
    ScreenBundle flat flat 0 k (fun _ => 1) (fun _ => 0) (fun _ => 0)
```

Proof of `deviation_of_jacobi`: `velocity` is `hasDerivAt_pair` with `De_a = 0` and `Dξ_b = w_b`. For
`law`, `hasDerivAt_pair` gives `pair(e_a, Dw_b) = -pair(e_a, R(ξ_b, v)v)`, which is
`-Σ rmAt(e_a, v, ξ_b, v)` by `pair_riemV`. Substitute `ScreenFrameG.decompose` for `ξ_b`. The frame at `s`
is a screen by `parallel_pair_const` and `speed_const`, and `g(v, ξ_b) = 0` by `jacobi_across`. Then
`rmAt_swap_right` kills the `v` term. `decompose` copies `Raychaudhuri.ScreenFrame.metric_eq` with `eta`
replaced by `G`: from `Mᵀ G M = G₀` and `G₀ G₀ = 1` it gets `M G₀ Mᵀ G = 1`.
`exists_screenBundle` is `exists_screenFrame` (it gives `l, e` at `p`) followed by `exists_bundle` with
`F₀ = (l, e₀, e₁)`, `ξ₀ = e`, `w₀ = 0`. Note that `ScreenBundle` only records the solution; that it obeys
`Deviation` is `ScreenBundle.deviation`, which is where `hg` and `hinv` enter.

Uses: M1 to M3; `Raychaudhuri.Deviation`, `deformation`, `ScreenFrame`, `ScreenFrame.metric_eq` (its
proof pattern), `screenTidal`, `exists_screenFrame`, `mdot`, `Horizon.eta`, `IsLightRay`, `quad`;
`Along.gAt_flat` for the flat witness.

### M5 `PlaneWave.lean`: a curved witness (about 7 h)

```lean
namespace FromAxioms.PlaneWave
open FromAxioms.AntiDeSitter (coord coord_deriv)
/-- `H = -(x₂² + x₃²)/4`. -/
noncomputable def profile : SmoothFn 4 := (-(1 / 4) : ℝ) • (coord 2 * coord 2 + coord 3 * coord 3)
def null : Fin 4 → ℝ := ![1, 1, 0, 0]
noncomputable def wave : Matrix (Fin 4) (Fin 4) (SmoothFn 4) :=
  flat + Matrix.of fun a b => (null a * null b) • profile
noncomputable def waveInv : Matrix (Fin 4) (Fin 4) (SmoothFn 4) := flat - flat * (wave - flat) * flat
theorem wave_symm : waveᵀ = wave
theorem wave_inverse : wave * waveInv = 1          -- Curvature.first_order_inverse, n null
theorem wave_at_line (s : ℝ) : gAt wave (s • LightSheets.ray) = eta
theorem wave_chris_line (s : ℝ) (c) : chris wave waveInv (s • LightSheets.ray) c = 0
/-- The screen directions `∂₂, ∂₃`. -/
def screenE : Fin 2 → Fin 4 → ℝ := ![![0, 0, 1, 0], ![0, 0, 0, 1]]
theorem wave_tidal_line (s : ℝ) :
    screenTidal (rmAt wave waveInv (s • LightSheets.ray)) LightSheets.ray screenE = 1
/-- The full tidal vector on the line, needed by the vector Jacobi law `w' = -Γ(v)w - R(ξ, v)v`
(the screen part `wave_tidal_line` is not enough). -/
theorem wave_riemV_line (s : ℝ) (b : Fin 2) :
    riemV wave waveInv (s • LightSheets.ray) (screenE b) LightSheets.ray *ᵥ LightSheets.ray = screenE b
theorem wave_not_flat : rmAt wave waveInv 0 2 0 2 0 ≠ 0
/-- The bundle `cos s` of `Raychaudhuri.example_bundle` is a screen bundle of the plane wave. -/
theorem wave_screenBundle :
    ScreenBundle wave waveInv 0 LightSheets.ray (fun s => Real.cos s • 1) (fun s => (-Real.sin s) • 1) (fun _ => 1)
theorem wave_ricci_ray : quad (ricciAt wave waveInv 0) LightSheets.ray = 2
```

`wave_chris_line`: every first derivative of `wave` is a multiple of `∂H`, which vanishes on
`x₂ = x₃ = 0`. `wave_tidal_line`: on the line the `ΓΓ` part of `Curvature.lowered_curvature_formula`
vanishes, and the second derivatives of `H` are `-1/2` on the diagonal. `wave_riemV_line`: by
`lowered_curvature_formula` on the line, the only nonzero lowered components are `rmAt(i, ν, i, σ)` and
their antisymmetry images, with `i ∈ {2, 3}` and `ν, σ ∈ {0, 1}`, each `1/4`: `H` depends only on `x₂, x₃`,
`∂₂∂₃H = 0`, and `h_{νσ} = H n_ν n_σ` with `n = (1, 1, 0, 0)`. Since `waveInv = eta` on the line (from
`wave_at_line` and `wave_inverse`), raising the first index changes no sign for `i = 2, 3`, so
`R^a_{ν b σ} k^ν k^σ = δ^a_b` for the screen directions `b` and every other component is zero. The
Jacobi fields are `ξ_b = cos s e_b` and `w_b = -sin s e_b`: on the line `Γ = 0`, so the law reads
`w_b' = -R(ξ_b, k)k = -cos s e_b`, which holds by `wave_riemV_line`. The geodesic is `s • ray` with constant
velocity, and the screen is `l = (1/2, -1/2, 0, 0)` with `e = ∂₂, ∂₃`. Estimate: `waveInv` algebra and
`wave_chris_line` about 2 h; the `SmoothFn` second derivatives and `wave_riemV_line`, `wave_tidal_line` about
3 h; `wave_screenBundle` and `wave_ricci_ray` about 2 h.

Optional, not in the estimate: a curved witness for `jacobi_of_family`. In `u = t + x`, `v = x - t` the
metric is `du dv + H du² + dy² + dz²`. Along `u = 2s` the geodesic equations give `y'' = -y`, and the null
condition gives `2v' + 4H + y'² = 0`, so with `y = λ cos s`, `z = 0`: `v' = λ² cos(2s)/2`,
`v = λ² sin(2s)/4`. In the plan's coordinates the family of null geodesics is
`X(s, λ) = (s - λ² sin(2s)/8, s + λ² sin(2s)/8, λ cos s, 0)`, which is `s • ray` at `λ = 0` with separation
`∂_λ X = (0, 0, cos s, 0) = ξ₀`. Checking it needs `Γ` off the line (first derivatives of `H` at
`y ≠ 0`), so it is much heavier than the rest of M5; do it only if `jacobi_of_family` gets a curved
witness requirement.

Uses: `AntiDeSitter.coord`, `coord_deriv`; `Curvature.flat`, `flat_mul_flat`, `first_order_inverse`,
`lowered_curvature_formula`, `Forces.eta` and the `eta_00` to `eta_33` lemmas; `LightSheets.ray`, `null_ray`;
`Raychaudhuri.example_bundle`; `Along.ricciAt` (defined in M1, so M5 can state `wave_ricci_ray`);
Schwarzschild.lean `smooth_*` as the template for SmoothFn computations. Source: griffiths2009, Chapter 17.

### M6 `Rays.lean`: the join to Jacobson's argument (about 3 h)

```lean
namespace FromAxioms.Rays
-- `ricciAt` is `Along.ricciAt` from M1.
/-- **Jacobson's geometric half for a smooth metric.** No assumption about light rays remains. The bundles
are those of the metric itself. -/
theorem jacobson_of_metric (g ginv : Matrix (Fin 4) (Fin 4) (SmoothFn 4)) (hg : gᵀ = g) (hinv : g * ginv = 1)
    (p : Fin 4 → ℝ) (hp : gAt g p = eta) (T : Matrix (Fin 4) (Fin 4) ℝ) (hT : T.IsSymm)
    (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0)
    (J J' K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Tk : (Fin 4 → ℝ) → ℝ → ℝ)
    (hbundle : ∀ k, IsLightRay k → k ≠ 0 → ScreenBundle g ginv p k (J k) (J' k) (K k))
    (hflux : ∀ k, IsLightRay k → k ≠ 0 → Tk k 0 = quad T k)
    (hTc : ∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s)
    (hclausius : ∀ k, IsLightRay k → k ≠ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ (Tk k) ε = hbar * κ / (2 * Real.pi) * (1 / (4 * hbar * G) * areaChange (expansion (J k) (J' k)) ε)) :
    ∃ f : ℝ, ricciAt g ginv p + f • eta = (8 * Real.pi * G) • T
theorem jacobson_of_metric_assumptions_can_hold (hbar G κ) (hh hG) : (all hypotheses with g = flat, p = 0, T = 0)
```

Proof: `jacobson_geometric_half_of_riemann` with `Rm := rmAt g ginv p`. `h1` and `h2` come from
`rmAt_swap_left` and `rmAt_swap_right`. `hRic` comes from `ricciAt_eq` with `ginv(p) = eta` (from
`hp`, `hinv` and `Raychaudhuri.eta_mul_eta`); `ricciAt_eq` gives `eta ρ μ` and `ricciOf` has `eta μ ρ`, which
agree because `Horizon.eta` is diagonal. `hR` comes from `Curvature.ricci_symm` evaluated at `p`.
`hdev` comes from `ScreenBundle.deviation hg hinv`; `hdet`, `hpar` and `hscreen` from `ScreenBundle.start hp`.
The flat witness gets `hp` from `Along.gAt_flat`.
Stretch witness for every metric: with `T = Ric(p)/(8πG)`, `f = 0`, the bundles from
`exists_screenBundle`, and `Tk k s = -θ(s)/(8πG s)` (value `R(k, k)/(8πG)` at `s = 0`, continuous by
`null-geodesic-focusing`), Clausius holds exactly. This shows that the theorem is not empty for any metric, curved
ones included.

Named hypotheses: none. The box's assumption is removed, not renamed. What remains are regularity and
normalization inputs, each a plain hypothesis: a smooth metric with a smooth inverse on one chart
(`Curvature.SmoothFn`, as everywhere in `Curvature.lean`), coordinates with `g(p) = η` at the point, and a
C³ family in `screenBundle_of_family`.

## 4. Risks

1. **The ODE on a product state.** Proving `ContDiff ℝ ∞` for the augmented vector field needs
   `smooth_contDiff` composed with a projection, for many entries. Mitigation: prove one lemma
   `contDiff_evalAt_comp (f : SmoothFn n) (L : E →L[ℝ] (Fin n → ℝ)) : ContDiff ℝ ∞ (fun z => evalAt (L z) f)`
   and let `fun_prop` do the rest. The state type `Fin N → Fin n → ℝ` is complete, which the theorem needs.
2. **Index sums.** `jacobi_of_linearized` with four nested `Finset` sums would be slow. Mitigation: keep
   everything as `Matrix` and `mulVec` (`chrisV`, `dChrisV`, `riemV`), prove `riemV_eq` once by
   `Finset.sum` linearity, and then use `noncomm_ring` or `abel` on matrices.
3. **`jacobi_of_family`, fderiv on `ℝ × ℝ`.** This is the hardest bookkeeping. Fallback: state the family
   with explicit partial derivatives (`HasDerivAt` in `s` and in `λ`, plus `ContDiffAt ℝ 3`) and obtain
   only the equality of mixed partials from `isSymmSndFDerivAt`. The Jacobson join does not need M3; it
   uses Jacobi fields as solutions of their equation. So a slip in M3 does not block M6.
4. **The converse is not proved.** That every Jacobi field is the separation of an actual family of
   geodesics needs differentiable dependence of ODE solutions on initial data, which Mathlib lacks
   (`IsPicardLindelof` gives only a Lipschitz flow). The join uses Jacobi fields, which are infinitesimally
   neighboring rays. M3 proves that actual neighboring rays obey the same law. The box should say so.
5. **One chart.** `SmoothFn 4` is smooth on all of `ℝ⁴`. That suffices for the local Jacobson argument
   and for the witnesses. Covariance under change of chart is the separate TODO item "A freely falling lab".
6. **The normalization `g(p) = η`.** It is not proved that every Lorentzian `g(p)` can be brought to `η`
   by a linear change of coordinates (Sylvester). That would be a small lemma if wanted. The Jacobson chain
   is stated in such coordinates already.
7. **Compile load.** M5 has 4×4 matrices of `SmoothFn 4` with `fderiv`. Work only on the line, where
   `Γ = 0` and `waveInv = eta`, so that `fin_cases` runs over few nonzero entries. `wave_riemV_line` needs
   the whole vector, not only the screen block, which is why M5 is now about 7 h. Batch the fixes before
   compiling (queue is full).
8. **Overlap.** The `einstein-equation-from-action` plan (`lean/drafts/plans/einstein.md`, M7) also evaluates `SmoothFn`
   matrices, with a matrix-valued `evalAt` of the same name. One definition: this plan's scalar
   `Along.evalAt` (an algebra map), with einstein's matrix version written `M.map (evalAt x)` (see M1). The
   untracked `DerivativeExpansion`, `Landauer` and `ModeCount` do not touch geometry; no overlap.
   `Maxwell.lorentz_force_from_field_equations` and the TODO item "A free particle follows a geodesic" will
   want `Geodesic.Geodesic` from M2; no duplication now.

Estimates: M1 5 h, M2 6 h, M3 9 h, M4 5 h, M5 7 h, M6 3 h; about 35 h in all.

## 5. Map and TODO changes when done

Map (the `given-light-sheet-regularity` box in `map/data-3.js`, and any patch entries with that id in later data files):
* Rename the id `given-light-sheet-regularity` to `rays` (no box uses `rays` yet) and update `focusing.d`. Set `k: 'pr'` and
  `s: 'The edge'`, and keep the label and `math: J''=-KJ`.
* `src`: `levicivita1927`, `synge1934`, `wald1984#Sections 3.3 and 9.2`, `docarmo1992#Chapters 2, 3 and 5`,
  `hawking1973#Section 4.2`, `griffiths2009#Chapter 17`, `misner1973#Chapter 11`. Add two entries to
  `map/sources.js`: `docarmo1992` (Manfredo Perdigão do Carmo, "Riemannian Geometry", Birkhäuser, 1992,
  `u: https://doi.org/10.1007/978-1-4757-2201-7`) and `griffiths2009` (Jerry B. Griffiths and Jiří
  Podolský, "Exact Space-Times in Einstein's General Relativity", Cambridge University Press, 2009,
  `u: https://doi.org/10.1017/CBO9780511635397`).
* `x`: "Geodesics are built in coordinates from the metric: a geodesic solves `γ'' = -Γ(γ', γ')`, and it
  exists by the Picard-Lindelöf theorem. A family of geodesics separates by a Jacobi field,
  `D²ξ = -R(ξ, k)k`. Along a light ray with a screen carried parallel, the separations across the ray obey
  `J'' = -KJ` with `K = R(e_a, k, e_b, k)`. Every light ray of every smooth metric has such a bundle, and a
  curved plane wave shows one with `K = 1`."
* `g`: "That every Jacobi field comes from an actual family of rays needs smooth dependence of ODE
  solutions on their initial values, which is not formalized. The bundle used by Jacobson's argument is
  made of Jacobi fields."
* `lean`: `Geodesic:exists_bundle`, `Geodesic:speed_const`, `Geodesic:jacobi_across`, `Geodesic:flat_line`,
  `Jacobi:jacobi_of_linearized`, `Jacobi:jacobi_of_family`, `ScreenBundle:deviation_of_jacobi`,
  `ScreenBundle:exists_screenBundle`, `ScreenBundle:screenBundle_of_family`, `PlaneWave:wave_screenBundle`,
  and keep `Raychaudhuri:Deviation`, `Raychaudhuri:screenTidal`.
* `d: ['einstein-tensor-conservation']`, plus what `tools/check.js` computes (for example `null-screen-ricci-trace` through `exists_screenFrame`).
* `jacobson.lean`: add `Rays:jacobson_of_metric` and `Rays:jacobson_of_metric_assumptions_can_hold`. Shorten
  `jacobson.g`, since the tidal trace is now computed from the metric's own bundles.
* Update the header of `Raychaudhuri.lean` ("What is taken as given": geodesic deviation) to point to
  `ScreenBundle.deviation_of_jacobi` and `Rays.jacobson_of_metric`. Update the essay paragraph (near line
  1379 of the essay, as audit B7-7 says) that calls the law an assumption. Then republish the proof map and
  the main page (standing go-ahead).

TODO (sections of the committed `TODO.md`; line numbers drift, so find each by its text):
* When this plan is saved as `lean/drafts/plans/rays.md`: in "Work in progress and plans", remove
  `given-light-sheet-regularity` from the "Plans being written" entry and add a line for it to the list of saved plans
  (`[rays](lean/drafts/plans/rays.md)`: geodesics, Jacobi fields and the screen bundle of every light ray,
  in 6 milestones), with the unfinished milestones. Also add the `evalAt` note to `einstein.md` M7 (see M1).
* When done: delete item 6 ("`given-light-sheet-regularity` (9). Geodesic deviation is a theorem of differential
  geometry...") of "Assumptions that can be proved", renumber, and lower the count in its opening sentence.
* In "Forces and geometry", delete the item "`given-light-sheet-regularity`. Lean has no geodesics on a curved spacetime yet."
  In the item before it ("The metric is the geometry every particle experiences...") replace "The next item
  derives `given-light-sheet-regularity`, the law for how neighboring geodesics separate." with "`Geodesic.Geodesic` is the
  geodesic and `Geodesic.flat_line` is Newton's first law. What is left is to show that a free particle
  follows one."
* Delete audit item B7-7 ("Partly done: `given-light-sheet-regularity`...", under "Fix what the audits found", Minor, "Horizon
  fields and thermodynamics"). `Rays.jacobson_of_metric` computes `K`, so `htidal` is discharged for the
  metric's own bundles. Update the essay line it names.
* In "Derive H from the nine axioms", "Define the claim before choosing a proof", remove `given-light-sheet-regularity` from
  the item "Derive the required gravitational dynamics from S1 to S4" ("close the inputs to ...").

## Skeptic points not adopted

All eleven points were checked and adopted. Notes on how:
* `ricciAt_eq`: stated with `ginv ρ μ` (matching `Curvature.ricci_eq_sum_lowered`) instead of adding `hg`,
  so it keeps only `hinv`.
* `exists_screenBundle` also drops `hg` and `hinv` (same reason as `exists_bundle`); they move to
  `ScreenBundle.deviation`, where they are used.
* The curved family is kept optional and outside the estimate.
