# Plan: the `einstein` box (Einstein's full equation)

Status today: `einstein` is `k: 'ci'` in `map/data-3.js:47`, citing einstein1915, deser1970, lovelock1971,
with `d: ['first-order', 'curvature']`. It has 6 direct dependents on the map (`lorentz-force` plus five
boxes in data-3/data-4) and 23 boxes downstream when the dependents' dependents are counted, using the
`d` fields of `map/data-*.js`. The TODO item is `TODO.md:283-288`. The headers of `Forces.lean` (line 33) and
`Curvature.lean` both say that the step to the full equation is not proved.

## 1. The two routes compared

### Deser 1970 (self-coupling)
Deser writes the free spin-2 action in first-order (Palatini) form. The variables are a densitized field
`h^{μν}` and an independent symmetric `Γ^α_{μν}`, on a flat background `η`. The field's own energy is
defined as the `η`-variation of the quadratic Lagrangian with `h^{μν}` and `Γ` held fixed. That variation
is the cubic term `h^{μν}(Γ^α_{μβ}Γ^β_{να} − Γ^α_{μν}Γ^β_{αβ})`, and it contains no `η`, so the series
stops after one step. The sum is the Palatini action of `𝔤^{μν} = η^{μν} + h^{μν}`. Varying `Γ`
makes `Γ` the Levi-Civita connection of the metric `g` with `𝔤 = √(−g) g^{-1}`. Then `η` has
dropped out.

Can it be formalized in this library's coordinates? Partly, and what gets proved is weaker:
* The library has no actions. The weak-field box was derived at the level of field equations
  (`Forces.spin_two_equation_unique`). Deser needs an Euler operator on Lagrangians that are polynomial
  in jets, and Mathlib has none (`MvPolynomial.pderiv` exists, but there is no Euler operator and no
  chain rule for `bind₁`).
* The densitized variables need `√(−det g)`. The algebra `A` of `Curvature.lean` has no square roots,
  so this would be extra data `s` with `s² = −det g`.
* The key physical step, "the field's own energy is the `η`-variation at fixed `h^{μν}` and `Γ`", is a
  prescription. Others have shown that it is not unique and that other energy tensors do not give
  Einstein's equation: Padmanabhan 2008, arXiv:gr-qc/0409089; Butcher, Hobson and Lasenby 2009,
  arXiv:0906.0926. Deser answers in 2010, arXiv:0910.2975. In Lean it would have to be a named
  hypothesis. Once it is granted, the remaining content is a polynomial identity plus the Palatini
  lemma. The lemma reuses `Curvature.leviCivita_unique` and `Curvature.exists_unique_connection`.
* It gives no uniqueness statement and no `Λ`.

Estimate: 5 milestones (Euler operator; first-order Fierz-Pauli and a link to `Forces.einstein`;
the cubic term and why the series stops; the Palatini lemma with densities; assembly and background
independence), about 25 hours. It leaves a contested prescription as a hypothesis.

### Lovelock 1971/1972 (uniqueness)
Lovelock 1972 (J. Math. Phys. 13, 874; doi:10.1063/1.1666069) works in four dimensions. Take any
rank-2 tensor `A^{ij}`, not assumed symmetric, built from `g`, `∂g` and `∂²g`, whose divergence on one
index vanishes identically. Then `A = a G + λ g`. Lovelock 1971 (J. Math. Phys. 12, 498;
doi:10.1063/1.1665613) handles `n` dimensions for symmetric `A`. There the extra Lovelock tensors
appear, and in 4D they vanish identically.

Can it be formalized? Yes, with hypotheses that are already on the map in spirit. The law is a tensor
(the same in every coordinate system), as `maxwell-curved` already assumes. It uses the metric and at
most two derivatives (`given-two-derivatives`). Its left side is conserved for every metric, because its
source is (S4 and `lorentz-force`). The work is finite-dimensional algebra plus one use of coordinate
invariance, and it builds directly on `Curvature.lean`. It also yields `Λ`, which the `jacobson` box
and `AntiDeSitter` already carry.

**Recommendation: formalize Lovelock. Keep Deser in the box text as the physical reading of S4** ("gravity's
own energy is a source"), cited but not formalized, and mention the critique.

### Does `Curvature.conserved_iff` shorten Lovelock?
Yes, but only the easy last step. Lovelock's theorem has two parts:
* (L1) A divergence-free natural tensor of second order in 4D is `a Ric + b R g + λ g`, with real
  constants `a, b, λ`. This is the hard part.
* (L2) Divergence-free forces `b = −a/2`.

`conserved_iff` (with `φ = b R + λ`) plus `smooth_constant` turns L2 into one line, once a witness
metric with non-constant scalar curvature exists. So the plan has two stages. Stage 1 proves the box
with L1 as one named hypothesis, in 2 milestones. Stage 2 discharges L1, in 5 milestones.

## 2. The route in plain words (and how it differs from Lovelock)

1. Covariance at one point: changes of coordinates that fix the point and whose Jacobian there is the
   identity leave the value of a tensor at that point unchanged. With such a change (Riemann normal
   coordinates to second order), any 2-jet of a metric becomes one with `∂g = 0` and
   `∂²g = −⅓(R_{acbd}+R_{adbc})`. So `E(jet) = F(g, Riem)` (Thomas's replacement step).
2. Conservation at one point: take a metric whose 3-jet is free. At a normal point the divergence of
   `E` is `g^{je} · D_R F_{ij}(g,R)[∂_e R]`, and `∂_e R` is a linear image of the free third derivatives.
   So `D_R F` annihilates every tensor that can arise as `∇R`.
3. Four dimensions: differentiate the identity from step 2 once more in `R`. The second derivative
   `D²_R F` is then antisymmetric over five indices that take values in `Fin 4`, so it is 0. Hence `F`
   is affine in `R` (Lovelock's dimension argument).
4. Invariance: an affine map `R ↦ F(η, R)` that commutes with Lorentz transformations is
   `a Ric + b R η + λ η`. Proof: diagonal reflections, permutations of the space axes, one rational
   rotation `(3/5, 4/5)` and one rational boost `(5/4, 3/4)`, then `linarith`. The constant part is
   handled with `Horizon.multiple_of_metric`. Linear changes `P` carry this from `η` to every
   Lorentzian `g`.
5. Conservation for every metric plus `Curvature.conserved_iff` gives `b = −a/2`, using a witness metric
   with non-constant scalar curvature. `Curvature.smooth_constant` makes `λ` a real number.
6. The first-order match (`Curvature.firstOrder_einstein_eq_candidate`, `Forces.only_einstein`) shows
   that `a ≠ 0` exactly when the weak-field limit is the weak-field equation. Dividing by `a` gives
   `G + Λ g = κ T`. Newton's limit (`Links.newton_weight_from_weak_field_equation`) gives `κ = 8πG`.

How it differs from Lovelock. Lovelock works directly in the jet variables `g_{ab,cd}`, uses Rund's
invariance identities throughout, and gets the final form from concomitant theory. Here coordinate
invariance is used once, in step 1, to reduce to `F(g, R)`. Everything after that is finite-dimensional
algebra in the curvature variables. The ratio `b = −a/2` comes from the library's existing contracted
Bianchi (`conserved_iff`) instead of being re-derived. The invariant theory in step 4 is done with a
finite set of rational Lorentz matrices rather than with Weyl's theorem. Navarro and Sancho 2008 take a
similar "natural tensor" view, using weight instead of order. It is cited as a cross-check.

## 3. Published sources (each resolved: DOI or arXiv, authors, year)

| key | reference | checked |
|---|---|---|
| lovelock1971 (already in `map/sources.js`) | D. Lovelock, *The Einstein tensor and its generalizations*, J. Math. Phys. 12, 498-501 (1971), doi:10.1063/1.1665613 | Crossref: title, author, 12(3) 498, 1971 |
| lovelock1972 (new) | D. Lovelock, *The Four-Dimensionality of Space and the Einstein Tensor*, J. Math. Phys. 13, 874-876 (1972), doi:10.1063/1.1666069 | Crossref: title, author, 13(6) 874, 1972. Abstract: in 4D the only divergence-free rank-2 tensors from `g, ∂g, ∂²g` are Einstein's and the metric |
| deser1970 (already present) | S. Deser, *Self-interaction and gauge invariance*, Gen. Rel. Grav. 1, 9-18 (1970), doi:10.1007/BF00759198 | Crossref |
| deser2010 (new, box text only) | S. Deser, *Gravity from self-interaction redux*, Gen. Rel. Grav. 42, 641-646 (2010), arXiv:0910.2975, doi:10.1007/s10714-009-0912-9 | arXiv |
| padmanabhan2008 (new, box text only) | T. Padmanabhan, *From gravitons to gravity: myths and reality*, Int. J. Mod. Phys. D 17, 367-398 (2008), arXiv:gr-qc/0409089, doi:10.1142/S0218271808012085 | arXiv |
| butcher2009 (new, box text only) | L. M. Butcher, M. Hobson, A. Lasenby, *Bootstrapping gravity: a consistent approach to energy-momentum self-coupling*, Phys. Rev. D 80, 084014 (2009), arXiv:0906.0926 | arXiv |
| navarro2008 (new) | J. Navarro, J. B. Sancho, *On the naturalness of Einstein's equation*, J. Geom. Phys. 58, 1007-1014 (2008), arXiv:0709.1928, doi:10.1016/j.geomphys.2008.03.007 | arXiv. The DOI resolves to Elsevier |
| epstein1975 (new, only if the fallback in M6 is used) | D. B. A. Epstein, *Natural tensors on Riemannian manifolds*, J. Differential Geom. 10, 631-645 (1975), doi:10.4310/jdg/1214433166 | Crossref. Note: Riemannian signature |
| einstein1915 (already present) | kept as the historical source of the equation | |

Weinberg's *Gravitation and Cosmology* (1972) §7.1 makes the same argument with quasi-linearity assumed.
It is not cited, because no DOI was verified.

## 4. Named hypotheses (Prop defs) and where they come from

* `CurvatureLaw F` (Stage 1 only, discharged in Stage 2). At each point the law's left side is
  `F(g, R)`, with `F` affine in the curvature `R` and covariant under linear changes `P`. Source:
  Lovelock 1972 (this is what his argument establishes), Navarro-Sancho 2008.
* `Natural E` (Stage 2). `E` is a function of the metric 2-jet that is unchanged by changes of
  coordinates tangent to the identity, and transforms as `Pᵀ E P` under linear changes. This is the
  covariance already assumed in `maxwell-curved` ("the law holds in every coordinate system"). The
  second-order part is in the type: `E : Jet2 → Matrix`. Source: Lovelock 1971/1972 ("tensorial
  concomitant"), and the `given-two-derivatives` box.
* `IdenticallyConserved E`. `E`'s divergence vanishes for every metric (Stage 1: smooth metrics on `ℝ⁴`;
  Stage 2: every 3-jet with an invertible `g0`). Source: Lovelock's hypothesis. The physical reason is
  that the source `T` is conserved for every configuration (`lorentz-force`, S4).
* `IsLorentzian g0 := ∃ P Pinv, P * Pinv = 1 ∧ g0 = Pᵀ * Horizon.eta * P`. This is a definition, not an
  assumption, so Sylvester's law is not needed.
* The existing `given-two-derivatives` box, with its text widened.

No new axiom is needed. The only new assumption box would be covariance. The plan proposes widening
`given-two-derivatives` instead ("a law built from the metric and at most two of its derivatives, the
same in every coordinate system"), to keep the inputs few.

## 5. Milestones

Stage 1 makes the box provable with `CurvatureLaw` as a hypothesis. Stage 2 removes that hypothesis.
Each milestone is one new file under `lean/FromAxioms/`.

### M6 `IsotropicFour.lean` (Stage 1, about 8 h): Lorentz-covariant affine laws are `a Ric + b R g + λ g`
Uses: `Horizon.eta`, `Horizon.multiple_of_metric`, `Horizon.IsLightRay`, `Forces.forall_fin4`,
`Fin.sum_univ_four`, `Curvature.first_bianchi` (for the shape of an algebraic curvature tensor).
```lean
abbrev CurvArray := Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ   -- R c d a b = R^a_{b c d}, as Curvature.curvature
def IsAlgCurv (g0 : Matrix (Fin 4) (Fin 4) ℝ) (R : CurvArray) : Prop   -- antisym in c d, g0*R c d antisym, first Bianchi
def ricciOf (R : CurvArray) : Matrix (Fin 4) (Fin 4) ℝ := fun b d => ∑ a, R a d a b
def scalarOf (ginv0 : Matrix (Fin 4) (Fin 4) ℝ) (R : CurvArray) : ℝ := ∑ b, ∑ d, ginv0 b d * ricciOf R b d
def pullCurv (P Pinv : Matrix (Fin 4) (Fin 4) ℝ) (R : CurvArray) : CurvArray :=
  fun c d => ∑ c', ∑ d', (P c' c * P d' d) • (Pinv * R c' d' * P)
def IsLorentzian (g0 : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ P Pinv, P * Pinv = 1 ∧ g0 = Pᵀ * Horizon.eta * P
structure CurvatureLaw (F : Matrix (Fin 4) (Fin 4) ℝ → CurvArray → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  affine : ∀ g0, ∃ (C : Matrix (Fin 4) (Fin 4) ℝ) (L : CurvArray →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ),
    ∀ R, IsAlgCurv g0 R → F g0 R = C + L R
  covariant : ∀ P Pinv g0 R, P * Pinv = 1 → F (Pᵀ * g0 * P) (pullCurv P Pinv R) = Pᵀ * F g0 R * P

theorem invariant_form_is_multiple_of_eta (C : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ Λ, Λᵀ * Horizon.eta * Λ = Horizon.eta → Λᵀ * C * Λ = C) : ∃ c : ℝ, C = c • Horizon.eta
theorem invariant_linear_is_ricci_and_scalar (L : CurvArray →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ Λ Λinv, Λ * Λinv = 1 → Λᵀ * Horizon.eta * Λ = Horizon.eta →
      ∀ R, IsAlgCurv Horizon.eta R → L (pullCurv Λ Λinv R) = Λᵀ * L R * Λ) :
    ∃ a b : ℝ, ∀ R, IsAlgCurv Horizon.eta R → L R = a • ricciOf R + (b * scalarOf Horizon.eta R) • Horizon.eta
theorem curvature_law_form (hF : CurvatureLaw F) :
    ∃ a b Λ : ℝ, ∀ g0 ginv0 R, IsLorentzian g0 → g0 * ginv0 = 1 → IsAlgCurv g0 R →
      F g0 R = a • ricciOf R + (b * scalarOf ginv0 R + Λ) • g0
theorem einstein_curvature_law (a Λ : ℝ) :      -- witness
    CurvatureLaw (fun g0 R => a • ricciOf R + (-(a/2) * scalarOf g0⁻¹ R + Λ) • g0)
```
Note on the constant part. Without symmetry, diagonal reflections kill the off-diagonal entries. For the
symmetric part, a boost along a null `k` gives `quad C k = s² quad C k`, so `quad C k = 0` on light rays,
and `Horizon.multiple_of_metric` finishes.

### M7 `Lovelock.lean` (Stage 1, about 6 h): Einstein's full equation
Uses: `Curvature.SmoothFn`, `smoothD`, `smoothD_apply`, `smoothD_commuting`, `leviCivita`,
`leviCivita_torsion_free`, `leviCivita_compatible`, `curvature`, `ricci`, `scalar`, `einstein`, `divergence`,
`conserved_iff`, `smooth_constant`, `smooth_einstein_tensor_conserved`, `smooth_einstein_equation`,
`firstOrder_einstein_eq_candidate`, `Forces.only_einstein`, `Links.newton_weight_from_weak_field_equation`.
```lean
abbrev M4 := Matrix (Fin 4) (Fin 4) (SmoothFn 4)
def evalAt (x : Fin 4 → ℝ) (M : M4) : Matrix (Fin 4) (Fin 4) ℝ := fun a b => M a b x
/-- E is computed pointwise from F. -/
def PointwiseLaw (E : M4 → M4 → M4) (F : ...) : Prop :=
  ∀ g ginv x, gᵀ = g → g * ginv = 1 →
    evalAt x (E g ginv) = F (evalAt x g) (fun c d => evalAt x (curvature (smoothD 4) (leviCivita (smoothD 4) g ginv) c d))
def IdenticallyConserved (E : M4 → M4 → M4) : Prop :=
  ∀ g ginv, gᵀ = g → g * ginv = 1 → (∀ x, IsLorentzian (evalAt x g)) →
    ∀ d, divergence (smoothD 4) (leviCivita (smoothD 4) g ginv) ginv (E g ginv) d = 0
/-- Witness: a Lorentzian metric whose scalar curvature is not constant:
    diag(-1, exp(t^2), 1, 1), with R = 2(1 + t^2) up to the sign convention. -/
theorem scalar_not_constant : ∃ g ginv : M4, gᵀ = g ∧ g * ginv = 1 ∧ (∀ x, IsLorentzian (evalAt x g)) ∧
    smoothD 4 0 (scalar (smoothD 4) (leviCivita (smoothD 4) g ginv) ginv) ≠ 0
theorem lovelock_four (hF : CurvatureLaw F) (hE : PointwiseLaw E F) (hc : IdenticallyConserved E) :
    ∃ a Λ : ℝ, ∀ g ginv, gᵀ = g → g * ginv = 1 → (∀ x, IsLorentzian (evalAt x g)) →
      E g ginv = a • einstein (smoothD 4) (leviCivita (smoothD 4) g ginv) g ginv + Λ • g
theorem einstein_full_equation (hF hE hc) (a ≠ 0 from the weak-field match) (T : M4) (hT : E g ginv = T) :
    ∃ Λ : ℝ, einstein (smoothD 4) (leviCivita (smoothD 4) g ginv) g ginv + Λ • g = (1 / a) • T
theorem weak_limit_fixes_scale : -- E's first-order part on a plane wave is a • (Forces.einstein k H); a ≠ 0 iff weak-einstein holds
theorem lovelock_assumptions_can_hold : CurvatureLaw Fein ∧ PointwiseLaw Eein Fein ∧ IdenticallyConserved Eein
```
For `b = −a/2`: apply `conserved_iff` with `φ = b • scalar + Λ` to the witness. This gives
`(b + a/2) • δ₀ R = 0`, and `δ₀ R ≠ 0` closes it.

### M1 `MetricJets.lean` (Stage 2, about 4 h): jets and the pointwise curvature
Uses: `Curvature.leviCivita`, `lowered_curvature_formula`, `lowered_symbols`, `SmoothFn`, `pd`,
`smoothD_apply`.
```lean
structure Jet2 where (g0 : Matrix (Fin 4) (Fin 4) ℝ) (g1 : Fin 4 → Matrix ..) (g2 : Fin 4 → Fin 4 → Matrix ..)
def Jet2.Valid (j : Jet2) : Prop        -- symmetric g0, g1 e, g2 e f; g2 symmetric in e f
def jetAt (g : M4) (x : Fin 4 → ℝ) : Jet2
def jetChristoffel (j : Jet2) (ginv0 : Matrix ..) : Fin 4 → Matrix ..
def jetCurv (j : Jet2) (ginv0 : Matrix ..) : CurvArray
theorem jetCurv_jetAt (g ginv : M4) (hg) (hinv) (x) :
    jetCurv (jetAt g x) (evalAt x ginv) = fun c d => evalAt x (curvature (smoothD 4) (leviCivita (smoothD 4) g ginv) c d)
theorem jetCurv_isAlgCurv (j) (hj : j.Valid) (hinv : j.g0 * ginv0 = 1) : IsAlgCurv j.g0 (jetCurv j ginv0)
```

### M2 `JetChange.lean` (Stage 2, about 7 h): how jets change with coordinates
Uses: Mathlib `fderiv_comp`, `ContDiff.comp`; `Curvature.pd`, `smoothD`.
```lean
/-- The change x = y + ½ Q(y,y) + ⅙ C(y,y,y), with Q and C symmetric in their lower indices. -/
def changeJet (Q : Fin 4 → Matrix ..) (C : Fin 4 → Fin 4 → Matrix ..) (j : Jet2) : Jet2
def linJet (P : Matrix ..) (j : Jet2) : Jet2
theorem changeJet_eq_comp (g : M4) (Q C) : jetAt (pullback (polyChange Q C) g) 0 = changeJet Q C (jetAt g 0)
def Natural (E : Jet2 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ Q C j, SymmQC Q C → E (changeJet Q C j) = E j) ∧ (∀ P Pinv j, P * Pinv = 1 → E (linJet P j) = Pᵀ * E j * P)
theorem jetCurv_changeJet : jetCurv (changeJet Q C j) ginv0 = jetCurv j ginv0       -- Riemann is a tensor
theorem jetCurv_linJet : jetCurv (linJet P j) (Pinv * ginv0 * Pinvᵀ) = pullCurv P Pinv (jetCurv j ginv0)
```
This also closes the TODO item "Derive the transformation law for connection coefficients … Show that
the extra terms cancel in the Riemann and Einstein tensors" (`TODO.md:257`), at the level of jets.

### M3 `NormalJets.lean` (Stage 2, about 5 h): the replacement step
```lean
def normalJet (g0 : Matrix ..) (R : CurvArray) : Jet2    -- g1 = 0, g2 = -(1/3)(R_acbd + R_adbc)
theorem jetCurv_normalJet (h : IsAlgCurv g0 R) (hinv) : jetCurv (normalJet g0 R) ginv0 = R
theorem exists_normal_change (hj : j.Valid) (hinv) : ∃ Q C, SymmQC Q C ∧ changeJet Q C j = normalJet j.g0 (jetCurv j ginv0)
theorem replacement (hE : Natural E) (hj) (hinv) : E j = E (normalJet j.g0 (jetCurv j ginv0))
theorem natural_gives_curvatureLaw_covariant (hE : Natural E) :   -- F g0 R := E (normalJet g0 R)
    ∀ P Pinv g0 R, ... F (Pᵀ*g0*P) (pullCurv P Pinv R) = Pᵀ * F g0 R * P
theorem einstein_jet_natural (a Λ) : Natural (einsteinJet a Λ)        -- witness
```

### M4 `ThirdJet.lean` (Stage 2, about 7 h): conservation at a point (Lovelock's first lemma)
Uses: Mathlib `ContDiffBump`, `fderiv_comp`, matrix-inverse smoothness; `Curvature.divergence`,
`smooth_einstein_tensor_conserved`.
```lean
structure Jet3 extends Jet2 where g3 : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
def divJet (E : Jet2 → Matrix ..) (j : Jet3) (ginv0 : Matrix ..) : Fin 4 → ℝ    -- chain rule with fderiv E
def IdenticallyConservedJet (E) : Prop := ∀ j : Jet3, j.Valid → ∀ ginv0, j.g0 * ginv0 = 1 → divJet E j ginv0 = 0
theorem divergence_evalAt (hE : ContDiff ℝ 1 E) (g ginv) :
    divergence (smoothD 4) (leviCivita ..) ginv (lawOfJet E g) d x = divJet E (jet3At g x) (evalAt x ginv) d
theorem jet3_realized (j : Jet3) (hj) (hinv) : ∃ g ginv : M4, gᵀ = g ∧ g * ginv = 1 ∧ jet3At g 0 = j   -- bump construction
theorem einstein_jet_conserved : IdenticallyConservedJet (einsteinJet a Λ)            -- witness, via jet3_realized
def derivCurv (g0 : Matrix ..) (g3) : Fin 4 → CurvArray   -- ∂_e R at a normal point, linear in g3
theorem lovelock_first_lemma (hE : Natural E) (hC : ContDiff ℝ 1 E) (hc : IdenticallyConservedJet E)
    (g0 ginv0 R g3) (h : IsAlgCurv g0 R) (hinv) (i : Fin 4) :
    ∑ j, ∑ e, ginv0 j e * (fderiv ℝ (fun R => E (normalJet g0 R)) R (derivCurv g0 g3 e)) i j = 0
```

### M5 `LovelockFour.lean` (Stage 2, about 8 h): affine in curvature in four dimensions
Uses: Mathlib `AlternatingMap.map_eq_zero_of_not_injective`, `ContDiff` second derivatives (symmetry
of `fderiv (fderiv ·)` via `second_derivative_symmetric`/`IsSymmSndFDerivAt`).
```lean
theorem five_indices_in_four (T : (Fin 5 → Fin 4) → ℝ) (hT : ∀ σ : Equiv.Perm (Fin 5), ∀ v, T (v ∘ σ) = Equiv.Perm.sign σ • T v) : T = 0
theorem second_derivative_vanishes (hF : ContDiff ℝ 2 (F g0)) (h★ : <conclusion of lovelock_first_lemma for all R, g3>) :
    ∀ R S S', IsAlgCurv g0 R → IsAlgCurv g0 S → IsAlgCurv g0 S' → fderiv ℝ (fderiv ℝ (F g0)) R S S' = 0
theorem natural_conserved_is_curvatureLaw (hE : Natural E) (hC : ContDiff ℝ 2 E) (hc : IdenticallyConservedJet E) :
    CurvatureLaw (fun g0 R => E (normalJet g0 R))
theorem lovelock_four_jets (hE : Natural E) (hC : ContDiff ℝ 2 E) (hc : IdenticallyConservedJet E) :
    ∃ a Λ : ℝ, ∀ j : Jet2, j.Valid → IsLorentzian j.g0 → E j = a • jetEinstein j + Λ • j.g0
```
Before writing Lean, work out the index argument on paper from Lovelock 1971 §2 and 1972, in the
`R`-variables. It should go: from (★), `D_R F` lies in the image of the transpose of the second-Bianchi
map. Differentiating once more, the symmetry of mixed partials combines with that cyclic antisymmetry to
give antisymmetry over 5 upper indices.

### Order and total
M6 → M7 (Stage 1: the box becomes `pr` with `CurvatureLaw` as its one named hypothesis), then
M1 → M2 → M3 → M4 → M5 (Stage 2: the `CurvatureLaw` hypothesis is proved from `Natural` and
`IdenticallyConservedJet`). That is 7 milestones, about 45 hours. `lovelock_four` is then re-proved
as a corollary of `lovelock_four_jets` plus `jetCurv_jetAt`.

## 6. Witnesses (every theorem gets one)
* `einstein_curvature_law` (M6), `lovelock_assumptions_can_hold` (M7), `scalar_not_constant` (M7: the
  hypotheses are not vacuous, and `b = −a/2` is forced).
* `einstein_jet_natural` (M3) and `einstein_jet_conserved` (M4): `einsteinJet a Λ` meets `Natural` and
  `IdenticallyConservedJet`.
* A non-example, `metric_only_law_fails` (M7): `E = Ric` meets `CurvatureLaw` but not
  `IdenticallyConserved` on the witness metric. So conservation is needed.

## 7. Risks
* M5 is the mathematical core and the highest risk. The 5-index antisymmetry must be derived exactly,
  and it may also need the covariance part of `Natural`, not only (★). Fallback: keep `CurvatureLaw.affine`
  as a named hypothesis (source lovelock1972), so Stage 1 still stands.
* M6: the invariant theory has 20 curvature components × 16 outputs. With rational generators it
  becomes many `linarith` goals, so compile time matters. Use `Fin.sum_univ_four` and `simp` lemmas in
  the style of `Forces.conserved_iff`. Fallback: cite navarro2008 for the invariant step as a hypothesis
  (Epstein 1975 is Riemannian only).
* M2: second-order chain rule for `SmoothFn` compositions. `Curvature.SmoothFn` is global on `ℝ⁴`, so
  polynomial changes are fine, but `fderiv` of `fderiv` of compositions is fiddly.
* M4: `jet3_realized` needs a bump function so that the metric has a global smooth inverse.
  `ContDiffBump` exists in Mathlib, but no matrix-inverse smoothness lemma for `Fin 4` matrices with
  this normed structure was found yet. Alternative: state `IdenticallyConservedJet` as the hypothesis
  (it is Lovelock's own form) and prove only the direction jet ⇒ smooth.
* Witness curvature computation for `diag(-1, exp(t²), 1, 1)`: the sign convention of
  `Curvature.ricci` must be checked (`hyp_ricci` gives `-hypMetric` for the hyperbolic plane).
* Lorentzian signature enters only through `IsLorentzian`. Results for other signatures are not claimed.
* Deser stays unformalized. The box text must say so, and must not imply that the self-coupling
  argument is settled (cite padmanabhan2008 and butcher2009 next to deser1970).

## 8. Map and TODO changes when done
`map/data-3.js`, box `einstein`:
* `k: 'ci'` → `'pr'`.
* `src: ["einstein1915", "lovelock1971", "lovelock1972", "deser1970", "navarro2008"]`.
* `x`: Lovelock's theorem in four dimensions is proved. A law built from the metric and at most two of its
  derivatives, the same in every coordinate system, whose left side is conserved for every metric, is
  `a G + Λ g`. Reducing first to the curvature at a point is the step taken from Thomas/Navarro-Sancho.
  The ratio comes from the conserved-mix result of the curvature box, and the first-order match fixes
  `a ≠ 0`. Deser's self-coupling (S4: gravity's own energy is a source) is the physical reading. It is
  cited, with its known ambiguity (Padmanabhan 2008; Butcher, Hobson and Lasenby 2009; Deser 2010).
* `g`: one coordinate patch. Lorentzian signature at every point. Covariance and conservation are taken
  as hypotheses (`Natural`, `IdenticallyConserved`). Until Stage 2 lands, `CurvatureLaw` is listed here.
* `lean`: `['Lovelock:lovelock_four', 'Lovelock:einstein_full_equation', 'Lovelock:lovelock_assumptions_can_hold', 'Lovelock:scalar_not_constant', 'IsotropicFour:curvature_law_form', 'IsotropicFour:invariant_linear_is_ricci_and_scalar', 'LovelockFour:lovelock_four_jets', 'LovelockFour:natural_conserved_is_curvatureLaw', 'ThirdJet:lovelock_first_lemma', 'NormalJets:replacement', 'JetChange:jetCurv_changeJet', 'Curvature:conserved_iff']`.
* `d: ['first-order', 'curvature', 'given-two-derivatives', 'weak-einstein']`.

Other files:
* `given-two-derivatives` (`map/data-2.js:136`): widen `x` to cover a law for the metric built from it
  and at most two derivatives, the same in every coordinate system. Add `lovelock1972` to `src`.
* `map/sources.js`: add `lovelock1972`, `navarro2008`, `deser2010`, `padmanabhan2008`, `butcher2009`
  with the data in section 3, then run `tools/mksources.py`.
* `map/formal.js`: register the new modules.
* `Forces.lean` header line 33 and the "What is not here" section of the `Curvature.lean` header: point
  to `Lovelock.lean`.
* `lorentz-force` `g` text: "Einstein's full equation, which is the cited box above" becomes "the box above".
* `TODO.md:283-288`: check off `einstein`, naming the hypotheses and noting that Deser is not formalized.
  `TODO.md:257` (transformation law, cancellation in Riemann): mark it partly done at the jet level (M2).
  `TODO.md:760` ("close the inputs to … `einstein` …"): `einstein` closed modulo
  `given-two-derivatives` and covariance.
* `lean/FromAxioms.lean`: import the 7 new modules.
* Republish both artifacts (standing go-ahead in memory).

## Skeptic's findings, to fix before proving

A second reader checked this plan against the sources and the library and did not pass it.
Fix each point in the plan before starting its milestones.

- Checked and correct: all 8 DOIs resolve on Crossref with the stated title, authors, volume, pages and year (Lovelock 1971 and 1972, Deser 1970 and 2010, Padmanabhan 2008, Navarro-Sancho 2008, Epstein 1975, Butcher-Hobson-Lasenby PRD 80 084014). All 4 arXiv ids resolve with the right authors (0910.2975, gr-qc/0409089, 0906.0926, 0709.1928). Every Curvature, Horizon, Forces and Links declaration the plan names exists with the stated meaning, as do Mathlib's AlternatingMap.map_eq_zero_of_not_injective, IsSymmSndFDerivAt and ContDiffBump. The direction of pullCurv and the ricciOf index order match Curvature.curvature and Curvature.ricci. The boost (5/4, 3/4) is Lorentz. The witness diag(-1, e^{t^2}, 1, 1) gives R = 2(1+t^2) in the library's standard sign (hyp_ricci = -hypMetric), so d_0 R = 4t is nonzero at t = 1. Using conserved_iff with phi = b*scalar + Lam to get b = -a/2 is valid.
- Circular justification (sections 1 and 4). The plan supports IdenticallyConserved by saying the source is conserved because of 'S4 and lorentz-force'. But lorentz-force has d: ['maxwell-curved', 'einstein', 'curvature']: it derives matter conservation from Einstein's equation. Fix: drop lorentz-force from the rationale. State IdenticallyConserved as Lovelock's own hypothesis (source lovelock1971 and lovelock1972), with the physical reading 'every conserved T can be a source for every metric' (S1 translations and S4). Do not cite any box downstream of einstein.
- Stage 1 overclaims 'one named hypothesis'. lovelock_four takes three substantive hypotheses. PointwiseLaw E F assumes that E depends on the 2-jet only through (g, Riem), which is Thomas's replacement theorem, Stage 2's M3. CurvatureLaw assumes F is affine in Riem, which is the 4D dimension argument, M5. IdenticallyConserved is the third. Taken together, PointwiseLaw and CurvatureLaw assume most of Lovelock's L1 and are stronger than his hypothesis, which allows any dependence on g, dg and d^2g. That breaks the rule that an assumption must be no stronger than its source. Fix: if the box goes 'pr' after Stage 1, its g text must list PointwiseLaw and CurvatureLaw explicitly as the assumption 'the law is linear in the curvature' (Weinberg's quasi-linearity has no DOI, so leave it unnamed). Better: keep k: 'ci' until Stage 2 lands, and in Stage 1 only add the Lean names to the box's lean list.
- Hypothesis domain mismatch between the stages. CurvatureLaw.affine and .covariant quantify over every g0, including singular and non-Lorentzian ones. Stage 2's natural_conserved_is_curvatureLaw cannot prove affinity at a g0 where no conservation information exists (singular g0, and in Stage 1 any non-Lorentzian g0). So M5 cannot discharge CurvatureLaw as stated. Fix: restrict both fields to IsLorentzian g0, or to g0 with an inverse. Use the same restriction in IdenticallyConservedJet. Section 4 currently says Stage 2 covers 'every 3-jet with an invertible g0', while Stage 1 says Lorentzian only.
- The plan says IsLorentzian as '∃ P, g0 = Pᵀ η P' means Sylvester's law is not needed. That is false for M4. jet3_realized must build a global metric that is Lorentzian at every x, so it needs Lorentzian matrices to form an open set, and that is a Sylvester-type fact. Fix: build the metric as g(x) = P(x)ᵀ η P(x) with P(x) = P0 + χ(x) q(x), where q is a polynomial. Solve order by order with δP = ½ η P0⁻ᵀ δg, which gives P0ᵀ η δP + δPᵀ η P0 = δg, so any 3-jet is reached. Then g is Lorentzian wherever det P ≠ 0. Get a smooth ginv = P⁻¹ η P⁻ᵀ from Matrix.inv_def (det⁻¹ • adjugate) and contDiffAt_inv. This also removes the 'no matrix-inverse smoothness lemma' risk, since polynomial entries divided by det are smooth.
- M5's argument is ill-posed in the R-variables. R ranges over the 20-dimensional subspace of algebraic curvature tensors. On a subspace, D_R F and D²_R F are fixed only up to the annihilator. 'D²_R F is antisymmetric over 5 indices' is a statement about a representative, and the fderiv of R ↦ E(normalJet g0 R) over all of CurvArray carries normalJet's projection (only R_acbd + R_adbc enters). Fix: do M5 in Lovelock's own free variables, g2 symmetric in (ab) and in (cd) at g1 = 0. Use replacement only to show ∂E/∂g1 = 0 at g1 = 0 (R is quadratic in g1). Then (★) is Lovelock's identity on ∂A^{ij}/∂g_{ab,cd} and his 5-index argument applies verbatim. Write the paper derivation into the plan before M5 is scheduled. It is currently missing, and it is the whole mathematical core.
- weak_limit_fixes_scale is a stub, and as worded it is wrong or vacuous. (a) firstOrder_einstein_eq_candidate lives in the wave model (waveD, cosWave), not on SmoothFn 4, and E : M4 → M4 → M4 is defined only on SmoothFn matrices, so the lemma cannot be applied to E. (b) The linearization of aG + Λg around η is a·G_lin + Λh. That equals a multiple of Forces.einstein only if Λ = 0, and η is a vacuum solution only if Λ = 0. (c) Forces.only_einstein gives the candidate as 2a·einstein with a possibly 0, so a ≠ 0 is an input ('gravity exists', S4), not a consequence. Fix: state einstein_full_equation with the hypothesis (ha : a ≠ 0) and name it. Drop weak_limit_fixes_scale, or state it in the wave algebra for the already-reduced aG + Λg with Λ = 0. Remove the claim that Links.newton_weight_from_weak_field_equation 'gives κ = 8πG'. That theorem relates the candidate's coefficient to the static attraction. It defines G through Newton's limit and does not compute a number.
- The Thomas replacement step is unsourced. Section 8's x text attributes the step to 'Thomas', and no verified citation is given. Fix: cite I. Kolář, P. W. Michor, J. Slovák, Natural Operations in Differential Geometry, Springer 1993, doi:10.1007/978-3-662-02950-3 (Crossref verified) for the reduction of natural operators to curvature at a normal point, or drop Thomas's name. Navarro-Sancho 2008 is cited for this step. Their arXiv abstract confirms they use weight > -2 (scale independence), not second order, so cite them as a cross-check only, as section 2 already says.
- The effort is underestimated. 45 h is not plausible. Realistic figures: M6 12-20 h (about 320 unknowns, and compile time with linarith over 4x4x4x4 arrays). M7 8-10 h (the witness curvature needs fderiv of exp(t^2) through leviCivita in SmoothFn; Schwarzschild.smooth_* is the template). M1 6 h. M2 12-15 h (second- and third-order multivariable chain rule through fderiv). M3 8 h (exists_normal_change is a large index computation). M4 12-15 h (bump, global inverse, chain rule on Jet3, derivCurv). M5 15-25 h (the math is unworked). Fix: re-estimate at about 80-100 h, or split M4 and M5 each into two files of a few hours, as the plan rules ask.
- Jet2 and Jet3 are declared as structures, but fderiv, ContDiff ℝ 2 E and IsSymmSndFDerivAt need NormedAddCommGroup and NormedSpace instances. A structure does not get them, and Matrix norms are only local instances in Mathlib. Fix: define Jet2 as a product of Pi types (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) × ..., which has the sup norm, or as an abbrev of one. Do the same for Jet3 and CurvArray, and avoid the Matrix type in the domain of E.
- The Jacobson route is not addressed, although the task asked for the jacobson box to be read. The box is already 'pr' and yields G + Λg = 8πG T. The plan should say why it is not used: TODO.md 'Derive the required gravitational dynamics from S1 to S4 ... Keep Jacobson's local entropy law out of this derivation' (now TODO.md:795). It should also say that the einstein box must not get 'jacobson' in d.
- TODO line references are stale against the current TODO.md. The einstein item is at 322-327 (the plan says 283-288). The connection-transformation item is at 296 (the plan says 257). 'close the inputs to ... einstein' is at 795 (the plan says 760). Fix: cite the items by their text, not by line number.
- Widening the given-two-derivatives box changes an assumption that weak-einstein and the Maxwell uniqueness proofs use in its current sense ('linear in the field and exactly two derivatives'). Fix: add the covariant, nonlinear clause as a second sentence and keep the linear one. Alternatively, put covariance (Natural) in the einstein box's g text as a named hypothesis, sourced to lovelock1971 and lovelock1972 ('tensorial concomitant'). Do not reword the existing assumption.
- Minor fixes. (1) Curvature.smooth_constant is not needed in M7: curvature_law_form already gives real constants a, b and Λ. Remove it from 'uses' (rule: only the hypotheses used). (2) jetEinstein, used in lovelock_four_jets, is never defined. Define it in M1 or M3. (3) For a non-symmetric E, state that divergence contracts the first index, as Curvature.divergence does (∑ b e, ginv b e * nablaLow e S b d), and check this against Lovelock 1972's convention. (4) The '13 dependents' in the task does not match the map. I recomputed 6 direct and 23 transitive dependents, which agrees with the plan, so keep that note.
