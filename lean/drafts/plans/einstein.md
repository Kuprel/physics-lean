# Einstein’s equation, self-coupling and uniqueness

[HeatEquation.einstein_from_horizons](../../FromAxioms/HeatEquation.lean) derives
the full metric equation with a single cosmological constant on a smooth chart.
It assumes a local heat and area law on light rays, compatible frames and
screen geometry, and a conserved stress tensor. The proof uses the smooth
contracted Bianchi identity in [Curvature](../../FromAxioms/Curvature.lean).
The map shows this derivation under `jacobson-einstein-equation`.

Two distinct problems remain. The `einstein-equation-from-action` box asks how a spin-2 field couples
to its own energy. Four-dimensional uniqueness asks which natural metric
tensors can enter the equation. Existing proofs for the linearized equation
and for an assumed curvature ansatz leave both questions open. This plan
compares the routes and develops the second one.

The [isotropy draft](../einstein/Isotropic.lean) treats constant invariants, a
witness for `CurvatureLaw` and transport under `IsotropicAtEta`. It still needs a
linear equivariant classification and the affinity argument in section 6.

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
box downstream of `einstein-equation-from-action`. In particular it is not a citation of `lorentz-force`. That
box has `d: ['curved-spacetime-maxwell', 'einstein-equation-from-action', 'einstein-tensor-conservation']` and derives matter conservation
from Einstein's equation, so using it to justify the hypothesis of `einstein-equation-from-action` would be
circular.

The law is a tensorial concomitant in Lovelock's sense. On this map that covariance is a
named hypothesis `Natural` on the `einstein-equation-from-action` box, sourced to Lovelock 1971 and 1972. It is
not the existing `given-two-derivative-gravity` assumption. That assumption stays word for word:
its math text is "the equations searched are linear in the field and have exactly two
derivatives", and its `x` text says the uniqueness proofs for light and for gravity search
among equations that are linear in the field and have exactly two derivatives. Lovelock's
concomitant is allowed to be nonlinear, so `given-two-derivative-gravity` is not added to `d`,
and `linearized-einstein-equation` is not added to `d` either. Lovelock does not derive the full equation
from the weak field.

The algebraic work builds on `Curvature.lean`. It can yield `Λ`. The Jacobson box is
already `pr` and also yields `G + Λ g` proportional to `T`, but it is not used. See
section 9. The `einstein-equation-from-action` box must not gain `jacobson-einstein-equation` in `d`.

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
  and 1972, "tensorial concomitant". This is the covariance hypothesis on the `einstein-equation-from-action`
  box. It does not reword `given-two-derivative-gravity`.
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

The working files are in `lean/drafts/einstein/`.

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

Uses: `Curvature.SmoothFn`, `smoothD`, `leviCivita`, `einstein-tensor-conservation`, `ricci`, `scalar`,
`einstein-equation-from-action`, `divergence`, `conserved_iff`, `smooth_einstein_tensor_conserved`,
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

M6a has a partial draft. M6b, M7, M1, M2, M3, M4a and M4b can proceed
independently of M5. The final results `lovelock_four` and `lovelock_four_jets`
need both M5 and M6b.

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
  of `CurvatureLaw` until the free-variable identities are proved.
* M6b is a large `linarith` problem. Check compilation time early. The constant
  piece is not a model of that cost: it has no curvature indices.
* M2 and M4a: higher derivatives of compositions through `fderiv`.
* M4b: the polynomial `q` has to be solved order by order; the inverse is then the
  adjugate formula, which is smooth on `det P ≠ 0`.
* The witness curvature must use the library sign.
* A uniqueness proof would still leave the dynamical self-coupling argument
  open. See the discussion of Deser and its limitations in section 1.

## 9. Scope of the heat argument

The heat argument assumes an entropy change proportional to the area change
of a local horizon. A derivation of the area law from gravitational dynamics
must establish the needed dynamics independently. Reusing the heat argument
for that step would put the conclusion among its own premises.
