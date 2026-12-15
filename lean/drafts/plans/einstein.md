# Plan: the `einstein` box (Einstein's full equation)

Status today: `einstein` is `k: 'ci'` in `map/data-3.js`, citing einstein1915, deser1970,
lovelock1971, with `d: ['first-order', 'curvature']`. It has 6 direct dependents and 23
transitive dependents, counted from the `d` fields of `map/data-*.js`. That count stays.
The box is not proved. This session does not install anything and does not edit the map,
`TODO.md`, or `lean/FromAxioms/`.

The TODO items below are cited by their text, not by line number.

* "`einstein`. Iterating the weak-field equation on its own energy produces Einstein's full
  equation (Deser 1970)..."
* "Derive the transformation law for connection coefficients, including second derivatives
  of the coordinate change. Show that the extra terms cancel in the Riemann and Einstein
  tensors."
* "Derive the required gravitational dynamics from S1 to S4. In particular, close the
  inputs to `given-linear`, `given-two-derivatives`, `einstein` and `given-rays`. Keep
  Jacobson's local entropy law out of this derivation so the proof cannot assume the area
  dependence it is meant to explain."

Milestones of this session live under `lean/drafts/einstein/`, not under `lean/FromAxioms/`.
`k` stays `'ci'` until Stage 2. Stage 1 does not make the box proved.

What this session starts, in `lean/drafts/einstein/Isotropic.lean`: the constant
Lorentz-invariant tensors, the witness that `a Ric + b R g + λ g` is a `CurvatureLaw`, and
transport of that form from `eta` under an extra hypothesis `IsotropicAtEta`. That file
does not prove the linear equivariant classification, does not prove `b = -a/2`, and does
not prove uniqueness in four dimensions. M5 is not scheduled.

## 1. The two routes compared

### Deser 1970 (self-coupling)

Deser writes the free spin-2 action in first-order (Palatini) form. The variables are a
densitized field `h^{μν}` and an independent symmetric `Γ^α_{μν}`, on a flat background
`η`. The field's own energy is defined as the `η`-variation of the quadratic Lagrangian
with `h^{μν}` and `Γ` held fixed. That variation is the cubic term
`h^{μν}(Γ^α_{μβ}Γ^β_{να} - Γ^α_{μν}Γ^β_{αβ})`, and it contains no `η`, so the series
stops after one step. The sum is the Palatini action of `𝔤^{μν} = η^{μν} + h^{μν}`.
Varying `Γ` makes `Γ` the Levi-Civita connection of the metric `g` with
`𝔤 = √(-g) g^{-1}`. Then `η` has dropped out.

Can it be formalized in this library's coordinates? Partly, and what gets proved is weaker:

* The library has no actions. The weak-field box was derived at the level of field
  equations (`Forces.spin_two_equation_unique`). Deser needs an Euler operator on
  Lagrangians that are polynomial in jets, and Mathlib has none (`MvPolynomial.pderiv`
  exists, but there is no Euler operator and no chain rule for `bind₁`).
* The densitized variables need `√(-det g)`. The algebra `A` of `Curvature.lean` has no
  square roots, so this would be extra data `s` with `s² = -det g`.
* The key physical step, "the field's own energy is the `η`-variation at fixed `h^{μν}`
  and `Γ`", is a prescription. Others have shown that it is not unique and that other
  energy tensors do not give Einstein's equation: Padmanabhan 2008, arXiv:gr-qc/0409089;
  Butcher, Hobson and Lasenby 2009, arXiv:0906.0926. Deser answers in 2010,
  arXiv:0910.2975. In Lean it would have to be a named hypothesis. Once it is granted, the
  remaining content is a polynomial identity plus the Palatini lemma. The lemma reuses
  `Curvature.leviCivita_unique` and `Curvature.exists_unique_connection`.
* It gives no uniqueness statement and no `Λ`.

Estimate if it were the route: 5 milestones (Euler operator; first-order Fierz-Pauli and a
link to `Forces.einstein`; the cubic term and why the series stops; the Palatini lemma
with densities; assembly and background independence), about 25 hours. It leaves a
contested prescription as a hypothesis. It is not the route below.

### Lovelock 1971/1972 (uniqueness)

Lovelock 1972 (J. Math. Phys. 13, 874; doi:10.1063/1.1666069) works in four dimensions.
Take any rank-2 tensor `A^{ij}`, not assumed symmetric, built from `g`, `∂g` and `∂²g`,
whose divergence on one index vanishes identically. Then `A = a G + λ g`. Lovelock 1971
(J. Math. Phys. 12, 498; doi:10.1063/1.1665613) handles `n` dimensions for symmetric `A`.
There the extra Lovelock tensors appear, and in 4D they vanish identically.

`IdenticallyConserved` is Lovelock's own hypothesis, sourced to those two papers. The
physical reading used here is: every conserved `T` can be a source for every metric (S1
translations, and S4, gravity's own energy included). That reading is not a citation of a
box downstream of `einstein`. In particular it is not a citation of `lorentz-force`. That
box has `d: ['maxwell-curved', 'einstein', 'curvature']` and derives matter conservation
from Einstein's equation, so using it to justify the hypothesis of `einstein` would be
circular.

The law is a tensorial concomitant in Lovelock's sense. On this map that covariance is a
named hypothesis `Natural` on the `einstein` box, sourced to Lovelock 1971 and 1972. It is
not the existing `given-two-derivatives` assumption. That assumption stays word for word:
its math text is "the equations searched are linear in the field and have exactly two
derivatives", and its `x` text says the uniqueness proofs for light and for gravity search
among equations that are linear in the field and have exactly two derivatives. Lovelock's
concomitant is allowed to be nonlinear, so `given-two-derivatives` is not added to `d`,
and `weak-einstein` is not added to `d` either. Lovelock does not derive the full equation
from the weak field.

The algebraic work builds on `Curvature.lean`. It can yield `Λ`. The Jacobson box is
already `pr` and also yields `G + Λ g` proportional to `T`, but it is not used. See
section 9. The `einstein` box must not gain `jacobson` in `d`.

**Recommendation: formalize Lovelock. Keep Deser in the box text as the physical reading
of S4** ("gravity's own energy is a source"), cited but not formalized, and mention the
critique (Padmanabhan 2008, Butcher-Hobson-Lasenby 2009, Deser 2010).

### Does `Curvature.conserved_iff` shorten Lovelock?

Yes, but only the easy last step, and only after the shape is known. Lovelock's theorem
has two parts:

* (L1) A divergence-free natural tensor of second order in 4D is
  `a Ric + b R g + λ g`, with real constants `a, b, λ`. This is the hard part. It is not
  a theorem of this plan until the linear classification (M6b) and the unscheduled
  affinity step (M5) both exist.
* (L2) Divergence-free forces `b = -a/2`.

`Curvature.conserved_iff` (with `φ = b • scalar + Λ`) turns L2 into one line, once a
witness metric with non-constant scalar curvature exists. `Curvature.smooth_constant` is
not used: the shape statement already gives real `a`, `b`, and `Λ`. The witness
`diag(-1, exp(t²), 1, 1)` gives `R = 2(1+t²)` in the library sign (`hyp_ricci = -hypMetric`),
so `∂₀ R = 4t ≠ 0` at `t = 1`.

Stage 1 does not discharge L1 and does not make the box `pr`. `PointwiseLaw` assumes the
normal-coordinate replacement (Stage 2, M3). `CurvatureLaw` assumes affinity in curvature
(the unscheduled M5). `IdenticallyConserved` is the third hypothesis. Together,
`PointwiseLaw` and `CurvatureLaw` are stronger than Lovelock's hypothesis, which allows
any dependence on `g`, `∂g`, and `∂²g`. If Stage 1 is written, the `g` text lists both
assumptions by those names, and `k` stays `'ci'`.

## 2. The route in plain words

1. Replacement at one point. Changes of coordinates that fix the point and whose Jacobian
   there is the identity leave the value of a natural tensor unchanged. In normal
   coordinates to second order, a 2-jet becomes one with `∂g = 0` and
   `∂²g` built from the curvature. So `E(jet) = F(g, Riem)` at that point. The citation
   is I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
   Springer 1993, doi:10.1007/978-3-662-02950-3. The name Thomas is not used. Navarro and
   Sancho 2008, arXiv:0709.1928, is a cross-check about weight (scale independence, weight
   greater than -2), not about second order.
2. At a normal point, after the replacement has given `∂E/∂g1 = 0` (curvature is
   quadratic in `g1`), conservation constrains `∂E/∂g2`. The free variables are the
   second partials `g2`, symmetric in `(ab)` and in `(cd)`, at `g1 = 0`. Raw `g_{ab,cd}`
   and `g_{cd,ab}` are independent. This is not a derivative along the
   algebraic-curvature subspace.
3. Four dimensions, affinity. Not scheduled. See section 6. The curvature-space argument
   "differentiate again and get a 5-index alternation" is ill-posed: on a subspace the
   derivative is fixed only up to the annihilator, and `normalJet` projects by
   `R_acbd + R_adbc`.
4. Invariance, split. The constant part is scheduled and started: a tensor `C` with
   `Λᵀ η Λ = η` implying `Λᵀ C Λ = C` is `C = c • η`. The proof uses diagonal sign
   matrices, the transpositions of axes 1 with 2 and of 1 with 3, and the boost
   `(5/4, 3/4)`. It does not use symmetry and does not use `Horizon.multiple_of_metric`.
   The linear part is not started: an equivariant linear map on algebraic curvatures
   should be `a Ric + b R η`, by those matrices plus the rotation `(3/5, 4/5)` and
   `linarith`, about 320 unknowns. Carrying a form already known at `η` to every
   Lorentzian metric is a separate transport lemma. It is not the classification.
5. Conservation for every Lorentzian metric, plus `Curvature.conserved_iff`, gives
   `b = -a/2` on the witness with non-constant scalar. Not started.
6. Scale. `a ≠ 0` is a hypothesis, "gravity exists" (S4), not a consequence.
   `Forces.only_einstein` gives the weak-field candidate as `2a • einstein` with `a`
   allowed to be 0. Dividing by `a` is only the last arithmetic step, under that
   hypothesis. `Links.newton_weight_from_weak_field_equation` relates the candidate's
   coefficient to the static attraction. It defines `G` through Newton's limit. It does
   not compute `κ = 8πG`. The linearization of `a G + Λ g` around `η` is
   `a • G_lin + Λ h`, which matches `Forces.einstein` only if `Λ = 0`.
   `Curvature.firstOrder_einstein_eq_candidate` lives in the wave algebra (`waveD`,
   `cosWave`), not on `SmoothFn 4`, so it is not applied to `E : M4 → M4 → M4`.
   There is no lemma `weak_limit_fixes_scale`.

How it differs from Lovelock. Lovelock works in the jet variables `g_{ab,cd}` and uses
Rund's invariance identities throughout. Here coordinate invariance is used in the
replacement step, and the ratio `b = -a/2` is the library's contracted Bianchi. The
invariant theory that replaces Weyl is a finite set of rational Lorentz matrices, and
only the constant piece is proved so far. Navarro and Navarro, "Lovelock's theorem
revisited", arXiv:1005.2386, avoid the integration argument and work on the normal-tensor
subspace. That paper is a cross-check, not the scheduled proof of affinity. Their
derivative is taken on that subspace, which is the annihilator problem above.

## 3. Published sources

| key | reference | role |
|---|---|---|
| lovelock1971 (in `map/sources.js`) | D. Lovelock, *The Einstein tensor and its generalizations*, J. Math. Phys. 12, 498-501 (1971), doi:10.1063/1.1665613 | symmetric concomitants; the identities for M5 were not copied, because the PDF was not in hand |
| lovelock1972 (new, later install) | D. Lovelock, *The Four-Dimensionality of Space and the Einstein Tensor*, J. Math. Phys. 13, 874-876 (1972), doi:10.1063/1.1666069 | abstract: in 4D the only divergence-free rank-2 tensors from `g, ∂g, ∂²g` are Einstein's and the metric. The non-symmetric index chase was not checked against the PDF |
| kolar1993 (new, later install) | I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer 1993, doi:10.1007/978-3-662-02950-3 | replacement of a natural operator by its value on curvature at a normal point |
| deser1970 (present) | S. Deser, *Self-interaction and gauge invariance*, Gen. Rel. Grav. 1, 9-18 (1970), doi:10.1007/BF00759198 | physical reading only |
| deser2010 (box text only) | S. Deser, *Gravity from self-interaction redux*, Gen. Rel. Grav. 42, 641-646 (2010), arXiv:0910.2975, doi:10.1007/s10714-009-0912-9 | reply on the energy prescription |
| padmanabhan2008 (box text only) | T. Padmanabhan, *From gravitons to gravity: myths and reality*, Int. J. Mod. Phys. D 17, 367-398 (2008), arXiv:gr-qc/0409089, doi:10.1142/S0218271808012085 | the prescription is not unique |
| butcher2009 (box text only) | L. M. Butcher, M. Hobson, A. Lasenby, Phys. Rev. D 80, 084014 (2009), arXiv:0906.0926 | same critique |
| navarro2008 (cross-check) | J. Navarro, J. B. Sancho, *On the naturalness of Einstein's equation*, J. Geom. Phys. 58, 1007-1014 (2008), arXiv:0709.1928, doi:10.1016/j.geomphys.2008.03.007 | weight, not second order |
| navarro2010 (cross-check only) | A. Navarro, J. Navarro, *Lovelock's theorem revisited*, arXiv:1005.2386 | affinity on the normal-tensor subspace; not a substitute for M5 |
| epstein1975 | D. B. A. Epstein, J. Differential Geom. 10, 631-645 (1975), doi:10.4310/jdg/1214433166 | not used; Riemannian signature |
| einstein1915 (present) | historical source of the equation | |

Weinberg's *Gravitation and Cosmology* (1972) assumes quasi-linearity and has no verified
DOI here, so it is not cited and the assumption is not given that name.

## 4. Named hypotheses

Types. `Ten`, `Curv`, `Jet2`, and `Jet3` are products of Pi types, so they carry the sup
norm. A structure does not get `NormedSpace`. `Matrix` norms in Mathlib are local
instances, not global, so `E` does not take a `Matrix` domain. `Matrix` multiplication is
used only as an operation, under the names `matMul`, `matTrans`, and `matInv`, because on
a Pi spelling `*`, `1`, and `⁻¹` are pointwise.

```text
abbrev Ten := Fin 4 → Fin 4 → ℝ
abbrev Curv := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Jet2 := Ten × (Fin 4 → Ten) × (Fin 4 → Fin 4 → Ten)
abbrev Jet3 := Jet2 × (Fin 4 → Fin 4 → Fin 4 → Ten)
```

`Curv` entry `R c d a b` is `R^a_{b c d}`, as in `Curvature.curvature`. `ricciOf R b d`
is `∑ a, R a d a b`, as in `Curvature.ricci`.

* `IsLorentzian g0 := ∃ P Pinv, matMul P Pinv = matOne ∧ g0 = matMul (matMul (matTrans P) eta) P`.
  This is the right algebraic definition. It does not build the realizing metric of a
  3-jet, and it does not remove Sylvester from M4b.
* `CurvatureLaw F`. Both fields quantify over `IsLorentzian g0` only.
  `affine`: on algebraic curvatures, `F g0` is an affine function of `R`.
  `covariant`: `F (Pᵀ g0 P) (pull P Pinv R) = Pᵀ (F g0 R) P` when `P * Pinv = 1`.
  Affinity is Lovelock's conclusion in four dimensions, not a hypothesis he assumes. It
  stays named until M5 exists. M5 is not scheduled, so this hypothesis is not discharged.
* `Natural E` (Stage 2). Unchanged by coordinate changes tangent to the identity at the
  point, and `E (linJet P j) = Pᵀ (E j) P` under linear changes. Source: Lovelock 1971
  and 1972, "tensorial concomitant". This is the covariance hypothesis on the `einstein`
  box. It does not reword `given-two-derivatives`.
* `PointwiseLaw E F`. The smooth law agrees with `F` on `(g(x), Riem(x))`. This assumes
  the replacement step (M3). Source of that step: Kolář, Michor, Slovák 1993.
* `IdenticallyConserved E`, and in Stage 2 `IdenticallyConservedJet E`. The divergence
  vanishes for Lorentzian metrics (Stage 1: smooth metrics on `ℝ⁴` that are Lorentzian at
  every point; Stage 2: every valid 3-jet with `IsLorentzian g0`). Same restriction in
  both stages. Source: Lovelock's hypothesis, as in section 1.
* `gravity_exists`: the coefficient `a` in the reduced equation is nonzero.

Divergence. For a tensor that need not be symmetric, `Curvature.divergence` contracts the
first index: `∑ b, ∑ e, ginv b e * nablaLow e S b d`. This plan uses that convention.
`A^i_j = ginv^{i p} E_{p j}`, and the identity is `∇_i A^i_j = 0`, not `∇_j A^{ij} = 0`.
Lovelock 1972's index convention was not checked, because that PDF was not in hand.
Navarro and Navarro contract the second index of a contravariant tensor. The two
conventions agree when `E` is symmetric.

`pullCurv`, checked against `Curvature`: for `g' = Pᵀ g P` and `P * Pinv = 1`,

```text
pull P Pinv R c d = ∑ c', ∑ d', (P c' c * P d' d) • (Pinv * (R c' d') * P)
```

Then `ricciOf (pull R) = Pᵀ * ricciOf R * P`. The scalar is invariant when the inverse
transforms as `Pinv * ginv * Pinvᵀ`. Both hold for every `R`, not only algebraic ones.
The scalar identity is the Frobenius pairing `∑ b d, M b d * S b d = trace(M * Sᵀ)`,
cycled with `Matrix.trace_mul_comm`.

No new axiom. Covariance is the named hypothesis `Natural` on this box, not a widening
of an existing assumption box.

## 5. Milestones

Files under `lean/drafts/einstein/`. Nothing here is copied into `lean/FromAxioms/` in
this session.

Scheduled work without M5 is about 62-75 hours. If M5 is later scheduled after the
invariance identities are copied from Lovelock 1971 section 2, add 15-25 hours and split
that step in two. The whole route is then about 80-100 hours. The old total of about 45
hours counted the linear classification and the 5-index argument as short.

### M6a `Isotropic.lean` (started)

Constant invariants, the isotropic witness, and transport. Import `FromAxioms.Horizon`
only. This does not state `curvature_law_form` and does not state
`invariant_linear_is_ricci_and_scalar`.

Proof of `invariant_constant_is_multiple`. Let `S(e)` be the diagonal matrix with entries
`e k` and `e k ^ 2 = 1`. Then `Sᵀ η S = η`, and `(Sᵀ C S) i j = e i * C i j * e j`.
Reflections (`e 0 = -1`, or `e a = -1` for a spatial axis) kill every off-diagonal entry.
After that, `(Bᵀ C B) i j = ∑ k, B k i * C k k * B k j` for any `B`. The permutation of
axes 1 and 2, and of 1 and 3, preserves `η` and forces `C 2 2 = C 1 1` and
`C 3 3 = C 1 1`. The boost `B 0 0 = B 1 1 = 5/4`, `B 0 1 = B 1 0 = 3/4`, and `1` on the
other diagonal, preserves `η` because `(5/4)² - (3/4)² = 1`. Its `(0,1)` entry gives
`(15/16)(C 0 0 + C 1 1) = 0`, so `C 0 0 = - C 1 1`. Hence `C = (C 1 1) • η`.
The hypothesis is satisfiable: `C = η`.

`IsotropicAtEta F` says there are `a b lam` such that, for every curvature array `R`,
not only the algebraic ones,

```text
F eta R = a • ricciOf R + (b * scalarOf (matInv eta) R + lam) • eta
```

That is stronger than equivariance on algebraic curvatures. M6b is what would prove it
from `CurvatureLaw` alone, and M6b is not started.

`transport_from_eta` assumes `CurvatureLaw F` and `IsotropicAtEta F`. For
`g0 = Pᵀ η P` with `P * Pinv = 1`, covariance and `pull P Pinv ∘ pull Pinv P = id` move
the form to `g0`, on every `R`. The same `a b lam` appear. The inverse used in the scalar
is `matInv g0 = Pinv * matInv eta * Pinvᵀ`, from `Matrix.mul_inv_rev` and
`Matrix.inv_eq_right_inv`.

The witness that both hypotheses can hold is the same family:

```text
isotropic a b lam g0 R =
  a • ricciOf R + (b * scalarOf (matInv g0) R + lam) • g0
```

It is a `CurvatureLaw` on Lorentzian metrics: the formula is affine on every `R`, and it
is covariant by `ricci_pull` and `scalar_pull`. It is isotropic at `eta`. `PointwiseLaw`
and `IdenticallyConserved` are not hypotheses of this file.

### M6b `LinearClass.lean` (not started, 12-20 h)

Equivariant linear maps on algebraic curvatures at `η`. Diagonal reflections, permutations
of the space axes, the rotation `(3/5, 4/5)`, the boost `(5/4, 3/4)`, then `linarith`.
About 320 unknowns. Fallback if this cannot be closed: keep the linear classification as
a named hypothesis. Do not cite Epstein 1975 for it (Riemannian signature). Navarro-Sancho
2008 is the wrong paper for this step.

### M7 `Ratio.lean` (not started, 8-10 h)

Uses: `Curvature.SmoothFn`, `smoothD`, `leviCivita`, `curvature`, `ricci`, `scalar`,
`einstein`, `divergence`, `conserved_iff`, `smooth_einstein_tensor_conserved`,
`smooth_einstein_equation`. Not `smooth_constant`. Not `firstOrder_einstein_eq_candidate`.
Not `Links.newton_weight_from_weak_field_equation` as a computation of `8πG`.

`scalar_not_constant`: the metric `diag(-1, exp(t²), 1, 1)` is Lorentzian, symmetric, and
invertible, and `∂₀` of its scalar is not zero. Template: `Schwarzschild.smooth_*`.

`ratio_from_conservation`: from `CurvatureLaw`, `PointwiseLaw`, and
`IdenticallyConserved`, get `b = -a/2` via `conserved_iff` and the witness. The `g` text
must still list `PointwiseLaw` and `CurvatureLaw`. This does not flip `k` to `pr`.

`einstein_full_equation` takes `(ha : a ≠ 0)`, named `gravity_exists`. The conclusion
stops at `einstein + (Λ / a) • g = (1 / a) • T`. It does not claim `κ = 8πG`.

`metric_only_law_fails`: `E = Ric` can satisfy `CurvatureLaw` and fail
`IdenticallyConserved` on the witness. So conservation is doing work in L2.

### M1 `MetricJets.lean` (not started, 6 h)

Jets as the Pi products in section 4. `jetAt`, `jetChristoffel`, `jetCurv`,
`jetCurv_jetAt`, `jetCurv_isAlgCurv`. Define `jetEinstein` here, before any later file
uses it:

```text
jetEinstein a lam j ginv =
  a • ricciOf (jetCurv j ginv)
    + (-(a / 2) * scalarOf ginv (jetCurv j ginv) + lam) • j.g0
```

### M2 `JetChange.lean` (not started, 12-15 h)

`changeJet`, `linJet`, `Natural`, `jetCurv_changeJet`, `jetCurv_linJet`. Polynomial
coordinate changes only, because `Curvature.SmoothFn` is global on `ℝ⁴`. This is the jet
form of the TODO item on the transformation law for connection coefficients and the
cancellation in the Riemann and Einstein tensors. It does not check that item off.

### M3 `NormalJets.lean` (not started, 8 h)

`normalJet`, `jetCurv_normalJet`, `exists_normal_change`, `replacement`. Also the
covariance half of `natural_gives_curvatureLaw`, not the affinity half. Witness:
`einstein_jet_natural`. Citation: Kolář, Michor, Slovák 1993.

### M4a `ThirdJet.lean` (not started, 8 h)

`divJet` by the chain rule (`fderiv`), `divergence_evalAt`, and the statement of
`IdenticallyConservedJet` restricted to `IsLorentzian j.g0`. Witness direction from the
smooth Einstein tensor toward the jet, using `smooth_einstein_tensor_conserved`. Define
`derivCurv` at a normal point.

### M4b `RealizeJet.lean` (not started, 8 h)

`jet3_realized` builds the metric, it does not quote Sylvester as a finished fact.

```text
g(x) = P(x)ᵀ η P(x),  P(x) = P0 + χ(x) q(x)
```

`q` is a polynomial matched order by order. The linear step is
`δP = (1/2) η P0^{-T} δg`, so `P0ᵀ η δP + δPᵀ η P0 = δg`. Any symmetric 3-jet is reached.
Where `det P ≠ 0`, `g` is Lorentzian by construction. A smooth inverse is
`ginv = P⁻¹ η P^{-T}`, and `Matrix.inv_def` writes `P⁻¹` as `det⁻¹ • adjugate`. Smoothness
is `contDiffAt_inv` on the scalar `det P`, not a search for a matrix-norm lemma.
`ContDiffBump` cuts `χ` off so the jet at the origin is the prescribed jet and `det P`
stays non-zero on the support.

### Order

M6a is started. Then M6b, M7, M1, M2, M3, M4a, M4b, if a later session continues. M5 is
not in this order. `lovelock_four` and `lovelock_four_jets` are not stated until M5 and
M6b exist. Stage 1 does not make `einstein` proved.

## 6. Why M5 is not scheduled

The affinity step has to be written in Lovelock's free variables before it can be a
milestone: `g2` symmetric in `(ab)` and in `(cd)`, at `g1 = 0`. Replacement is used only
to show `∂E/∂g1 = 0` at `g1 = 0`, because `R` is quadratic in `g1`.

What can be justified from `Curvature.divergence`, at a normal point, after that
vanishing and with `Γ = 0`. The third partial `g_{ab,cdi}` is symmetric in `c, d, i`, so

```text
∂A^i_j / ∂g_{ab,cd} + ∂A^c_j / ∂g_{ab,di} + ∂A^d_j / ∂g_{ab,ic} = 0
```

This cycles the contracted first index. The free index `j` stays. It is not five-pair
symmetry, and it does not by itself force the second derivative to vanish.

What the cross-check proves, on a different space. Navarro and Navarro, arXiv:1005.2386,
Lemma 1.9: if `∇_j A^{ij} = 0`, then

```text
∂A^{ij}/∂g_{ab,cd} + ∂A^{id}/∂g_{ab,jc} + ∂A^{ic}/∂g_{ab,dj} = 0
```

They contract the second index of a contravariant tensor. For symmetric `E` this is the
same identity up to renaming. Lemma 2.1: a divergence-free normal tensor is symmetric in
each pair, symmetric under pair interchange, and any three consecutive indices have
cyclic sum zero. The equality `T_{ijkl} = T_{klij}` uses the cyclic sum in the definition
of the normal-tensor space, not only the divergence. Lemma 2.2: if `m > [(n-1)/2]` then
that space is zero. For `n = 4` and `m = 2` there are 10 indices and only 8 slots, so
some value repeats at least three times. Pair symmetries reduce the picture to `aaabc…`
or `abacad…`; the cyclic sum kills the first, and the second is proportional to the
first. The second derivative vanishes, so the tensor is affine in second derivatives.
Weyl's theorem is used only for the dimension of the invariant space, which this plan
would replace by M6b. Their differentiation is on the normal-tensor subspace. That is the
argument the curvature variables made ill-posed, so it is a cross-check, not M5.

What is missing for a free-variable proof. Lovelock and Rund's chapter on divergence-free
tensors (OCR only; no clean PDF) treats

```text
A^{ij;ab,cd;rs,tu} := ∂²A^{ij} / ∂g_{rs,tu} ∂g_{ab,cd}
```

as a 10-index density with symmetry in each of five pairs, symmetry under interchange of
those pairs, and a cyclic identity. The conclusion that this second partial vanishes for
`n = 4` assumes, in the OCR of (4.35), that `A^{ij} = A^{ji}`. The invariance identities
that would give pair interchange between an output index of `A` and a derivative pair
(the OCR's (4.5)-(4.12), and Lovelock 1971 section 2) were garbled and were not readable.
Without them, `g_{ab,cd}` and `g_{cd,ab}` stay independent, and Lemma 2.2 does not apply
to raw `g2`. Those identities are the derivation that would have to be written out before
M5 could be scheduled. They are not written here. M5 is not scheduled, and neither is the
non-symmetric 1972 extension.

## 7. Witnesses

* M6a: `invariant_hypothesis_satisfiable` (`C = η`). `curvatureLaw_satisfiable` and
  `isotropicAtEta_satisfiable` (the family `isotropic a b lam`). `eta_isLorentzian`.
  `zero_isAlgCurv`.
* M7, when written: `scalar_not_constant`, and `metric_only_law_fails`.
* M3 and M4a, when written: `einsteinJet` meets `Natural`, and its smooth divergence
  vanishes.

## 8. Risks

* M5 is not a fallback hypothesis hiding inside a proof. Affinity stays an explicit field
  of `CurvatureLaw` until a later session writes the free-variable identities.
* M6b is a large `linarith` problem. Compile time is part of the 12-20 h. The constant
  piece is not a model of that cost: it has no curvature indices.
* M2 and M4a: higher derivatives of compositions through `fderiv`.
* M4b: the polynomial `q` has to be solved order by order; the inverse is then the
  adjugate formula, which is smooth on `det P ≠ 0`.
* The witness curvature must use the library sign.
* Deser stays unformalized. The box text, when it is eventually rewritten, says so and
  cites Padmanabhan 2008 and Butcher, Hobson, and Lasenby 2009 next to Deser 1970 and
  Deser 2010.

## 9. Jacobson is not this derivation

The Jacobson box is already proved, from the screen entropy and the focusing of light
rays, and it yields Einstein's equation with a cosmological term. It is not an input to
`einstein`. The TODO item quoted in the status section says to keep Jacobson's local
entropy law out of the derivation of the dynamics from S1 to S4, so the proof cannot
assume the area dependence it is meant to explain. `Horizon.lean` is the algebraic half
of that argument (`multiple_of_metric`). This derivation does not import the entropy law,
and `d` does not gain `jacobson`.

## 10. Later install steps (not done in this session)

Do not edit `map/`, `TODO.md`, `lean/FromAxioms.lean`, or `tools/mksources.py` for this
plan. When a later session installs a finished proof:

* Leave `k: 'ci'` until Stage 2 has removed `PointwiseLaw` and `CurvatureLaw`.
* `g` text, while those two remain: one coordinate patch; Lorentzian signature at every
  point; `Natural` (Lovelock 1971 and 1972); `IdenticallyConserved` (Lovelock's
  hypothesis); `PointwiseLaw`; `CurvatureLaw`. After Stage 2, drop the last two.
* Do not add `given-two-derivatives`, `weak-einstein`, `jacobson`, or `lorentz-force` to
  `d`. Leave `d: ['first-order', 'curvature']`.
* Do not reword `given-two-derivatives`.
* Sources to add before `mksources.py`: lovelock1972, kolar1993, deser2010,
  padmanabhan2008, butcher2009. navarro2008 and arXiv:1005.2386 are cross-checks in the
  text, not the proof. Then `map/formal.js`, the `FromAxioms.lean` imports, and the
  headers of `Forces.lean` and `Curvature.lean`.
* The `einstein` TODO item can be checked only when the hypotheses that remain are the
  ones the text names, and when Deser is still described as not formalized.
* The connection-transformation TODO item is only partly touched, at jet level, by M2.
* The S1-to-S4 TODO item stays open while `given-two-derivatives`, `given-rays`, or
  `Natural` remain inputs. Jacobson's law stays out.

## Resolved

Kept, already correct, and not changed: the eight DOIs and four arXiv ids; the named
declarations in `Curvature`, `Horizon`, `Forces`, and `Links`; Mathlib's
`AlternatingMap.map_eq_zero_of_not_injective`, `IsSymmSndFDerivAt`, and `ContDiffBump`;
the direction of `pullCurv` and the index order of `ricciOf`; the boost `(5/4, 3/4)`;
the witness scalar `R = 2(1+t²)` and `∂₀ R = 4t` at `t = 1`; and `conserved_iff` with
`φ = b • scalar + Λ`.

1. Circular `lorentz-force`: sections 1 and 4 justified `IdenticallyConserved` by S4 and `lorentz-force`, whose `d` contains `einstein`. Changed: `IdenticallyConserved` is Lovelock's own hypothesis (1971 and 1972), read physically as "every conserved `T` can be a source for every metric" (S1 translations and S4), and no box downstream of `einstein` is cited.
2. Stage 1 was described as one hypothesis and was going to set `k: 'pr'`. `PointwiseLaw` assumes the normal-coordinate replacement (M3) and `CurvatureLaw` assumes affinity (M5), both stronger than Lovelock's hypothesis. Changed: `k` stays `'ci'` until Stage 2, and the `g` text lists `PointwiseLaw` and `CurvatureLaw` by name until then.
3. `CurvatureLaw.affine`, `.covariant`, and `IdenticallyConservedJet` quantified over every `g0`, including singular metrics, and the two stages disagreed on invertible versus Lorentzian. Changed: all three are restricted to Lorentzian `g0`.
4. `IsLorentzian` as `∃ P, g0 = Pᵀ η P` was said to remove Sylvester, which is false for `jet3_realized`. Changed: M4b builds `g(x) = P(x)ᵀ η P(x)` with `P(x) = P0 + χ(x) q(x)`, solved by `δP = (1/2) η P0^{-T} δg`, Lorentzian where `det P ≠ 0`, with `ginv` smooth via `Matrix.inv_def` and `contDiffAt_inv`.
5. M5 in the `R` variables was ill-posed (the derivative is fixed only up to the annihilator), and the paper's 5-index derivation was not written. Changed: M5 is not scheduled; section 6 records the first-index identity this divergence does give, records Navarro and Navarro arXiv:1005.2386 as a cross-check on the normal subspace, and records that the free-variable invariance identities (Lovelock 1971 section 2, Lovelock-Rund (4.5)-(4.12)) were not readable.
6. `weak_limit_fixes_scale` was a stub, and it claimed that `Links.newton_weight_from_weak_field_equation` computes `κ = 8πG`. Changed: the lemma is dropped; `a ≠ 0` is the named hypothesis that gravity exists; Newton's limit defines `G`; the linearization matches `Forces.einstein` only for `Λ = 0` in the wave algebra, which is not the type of `E`.
7. The replacement step was attributed to Thomas, and Navarro-Sancho 2008 was cited as if it were the second-order source. Changed: the citation is Kolář, Michor, and Slovák, Springer 1993, doi:10.1007/978-3-662-02950-3, and Navarro-Sancho 2008 is a weight cross-check only.
8. The total of about 45 hours was not believable (M6 alone is 12-20 h of linear algebra, M5 was unworked). Changed: M4 is split into M4a and M4b, M6 is split into M6a (started) and M6b (12-20 h), M5 is unscheduled at 15-25 h, scheduled work is about 62-75 h, and the route with M5 is about 80-100 h.
9. `Jet2` and `Jet3` were structures, so `fderiv` had no norm, and `CurvArray` used `Matrix` in the domain of `E`. Changed: `Jet2`, `Jet3`, and `Curv` are products of Pi types, and `E` does not take a `Matrix` domain.
10. The Jacobson route was not addressed. Changed: section 9 keeps the local entropy law out, quotes the S1-to-S4 TODO item, and states that `einstein` does not gain `jacobson` in `d`.
11. TODO items were cited by stale line numbers (the plan said 283, 257, and 760). Changed: they are cited by the bullet text in the status section, and `TODO.md` is not edited.
12. The plan reworded `given-two-derivatives`, which the linear uniqueness proofs use in its present sense. Changed: that text stays "linear in the field and exactly two derivatives"; covariance is the named hypothesis `Natural` on the `einstein` box, sourced to Lovelock 1971 and 1972, and it is not added to `d`.
13. Minor: M7 listed unused `Curvature.smooth_constant`; `jetEinstein` was used in `lovelock_four_jets` before it was defined; the divergence index for a non-symmetric `E` was unstated. Changed: `smooth_constant` is dropped; `jetEinstein` is defined in M1; divergence contracts the first index as `Curvature.divergence` does; the 1972 PDF was not checked; the dependent count stays 6 direct and 23 transitive.
14. Milestones were files under `lean/FromAxioms/`. Changed: this session writes under `lean/drafts/einstein/`, and section 10 records map and import edits as later install steps.
