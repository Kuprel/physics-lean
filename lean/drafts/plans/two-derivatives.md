# Two-derivative equations

The original plan covered two inputs now tracked separately in TODO. Use `given-two-derivative-gravity` for spin two and `given-two-derivative-electromagnetism` for spin one.

Key: two-derivatives. Revised after the skeptic's review (all points adopted; see the last
section). Status: assumed box `given-two-derivative-gravity` (`map/data-2.js:136`, `k: 'as'`, src
weinberg1979, donoghue1994). It has two direct users: `flat-spacetime-maxwell` (`data-2.js:161`) and
`linearized-einstein-equation` (`data-2.js:174`). Through them it reaches `light-and-gravity-wave-speed`, `electric-repulsion-gravitational-attraction`, `curved-spacetime-maxwell`,
`einstein-tensor-linearization`, `local-phase-invariance`, `quantum-electrodynamics`, `einstein-equation-from-action` and everything after them: 23 checked results.
Committed TODO: priority item 4 ("`given-two-derivative-gravity` (23), in part. The exact form is false,
since the axioms allow more derivatives; prove that those terms are suppressed by powers of the
energy over the Planck energy") and the item under "Forces and geometry" ("Derive the two-derivative
approximation for the linearized equations. Bound the errors from higher terms using
`Scales.suppression_identity`. Suppression alone does not imply vanishing."). The "Two connections"
item also asks to name `FixesExchange` in this box.

## 1. What is proved and what stays an input

The box today says the searched equations are linear and have exactly two derivatives. Both
`Forces.maxwell_unique` and `Forces.spin_two_equation_unique` search the two-derivative family only
(`Forces.candidate1 a b`, `Forces.candidate a b c d e`). The plan replaces "exactly two derivatives"
by "any dependence on the wave vector through `k·k`": the coefficients are arbitrary functions of
`k·k`, so every finite or infinite number of derivatives is allowed, and so are non-polynomial
(nonlocal) terms. It proves what that larger family looks like, and proves that the two-derivative
part dominates at low energy. Three facts carry the plan; all three were checked with exact rational
arithmetic before writing (random `k`, `h`, sources; the per-wave test fields below were checked
for rank at `s = 0, 1/3, -2, 1`).

**(a) Spin 1, exact at every order.** For one wave, the most general covariant equation is
`F(k²) A_μ + G(k²) k_μ (k·A)` with functions `F`, `G`. Its divergence is `(F + k² G)(k·A)`. So it
can be fed by a conserved current for every `A` at a wave `k` exactly when `F(k²) = -k² G(k²)`, and
then it is `-G(k²)` times Maxwell's operator `Forces.candidate1 1 (-1)`. Higher derivatives do not
change Maxwell's equation; they only multiply it by a function of `□`. At `k² = 0` this forces
`F(0) = 0`: no photon mass. With the equation `-G(k²) · candidate1 1 (-1) k A = J`, the exchange
between conserved currents is `J'·A = -J'·J / (k² G(k²))` (from `-G k² (J'·A) = J'·J`).

**(b) Spin 2, two structures at every order.** For a symmetric field there are six covariant
structures (`h`, `k(hk)+(hk)k`, `kk tr h`, `η tr h`, `η khk`, `kk khk`), each with a function of
`k²` in front. At each value `s` of `k²`, conservation gives three linear relations, invariance
under changes of coordinates three more, and together they leave two free numbers:

    K(h) = A(k²) · E(h) + B(k²) · S(h),     A = -f₁, B = f₅,
    E = Forces.candidate 1 (-1) 1 (-1) 1  (= 2 · Forces.einstein),
    S(h)_μν = (k_μ k_ν - k² η_μν)(k·h·k - k² tr h)   (linearized R², four derivatives).

So the two-derivative family is not "the" answer: `S` is allowed by every demand and is outside it.
But the only two-derivative piece is `A(0)·E`, which is Einstein's. Reciprocity (the equation comes
from an action) inside the six-structure family says exactly that the coefficients of `kk tr h`
and `η khk` agree at every `k ≠ 0`; with conservation this gives the gauge condition at every order
(Feynman's argument, which does not use the coefficients).

Every value of `s` is reached by one wave vector with no square roots,
`k_s = ((1 - s)/2, (1 + s)/2, 0, 0)`, `ksq k_s = s`, `k_s ≠ 0` (it is null at `s = 0` and is `tK`
at `s = 1`). All relations are proved at `k_s` with three test fields each, so no polynomial
identity theorem is needed and the case `s = 0` is covered by the same proof.

**(c) The exchange, closed form.** For a conserved symmetric `T'` and any solution `h` of
`A E(h) + B S(h) = T` at a wave vector with `2A - 3k²B ≠ 0`:

    k² A (T'·h) = T'·T - trT' trT · (A - k²B)/(2A - 3k²B)
               = [T'·T - ½ trT' trT] - trT' trT · k²B / (2(2A - 3k²B)).

The first bracket is Einstein's exchange (`einstein_exchange` of the polarization draft). Dividing
by `k²A`, the correction is `-trT' trT · B / (2A(2A - 3k²B))`. It has no pole at `k² = 0`, but it is
not a pure contact term: it has a pole where `2A = 3k²B`, a massive scalar (for constant `A`, `B` at
`k² = 2A/(3B)`, of either sign; this plan does not classify it as ghost or tachyon). In position
space that is a Yukawa term of range about `ℓ_P √|β|`, not `δ³(r)`.
At first order in `B` the correction is the constant `-trT' trT · B(0)/(4A(0)²)`, and a constant
in momentum space is the `δ³(r)` contact term Burgess 2004, Section 4.1.2 finds at one
curvature-squared vertex; his exact propagator has the extra pole. Its size relative to the main
term is `k²B/A`, i.e. `β (ℓ_P k)² = β (E/E_P)²` with `β` dimensionless.

What can be proved from this, and what cannot:

* Proved, with no new input beyond covariance, conservation and reciprocity: (a); (b); (c); the
  scaling statement that rescaling all momenta by `t` and dividing by `t²` sends the equation to
  `A(0) · E` as `t → 0`, under the weak hypotheses `A` continuous at 0 and `s B(s) → 0` (which also
  hold for the non-analytic `s log|s|` terms that loops produce); and, for coefficients given by a
  derivative series of two-scale size, an explicit bound on the exchange correction.
* Not provable: that the higher terms vanish (they need not; Donoghue 1994 says quantum corrections
  generate them), and that the dimensionless coefficients are of order one. Experiment bounds the
  curvature-squared ones only by about `10^74` (Donoghue 1994, Section 3), and those of higher
  powers of `R` have "essentially no experimental constraints" (same section, after eq. (14)). So
  the size constant `Cb` is a parameter of every bound.
* Two scales, not one. One curvature-squared vertex is suppressed by `(E/M_p)²` (Burgess 2004,
  Section 3.2; Donoghue 1994, eq. (23)). Terms past curvature-squared come with `1/m²` where `m` is
  the lightest heavy particle integrated out, e.g. the electron (Burgess 2004, eq. (3.1)), and each
  extra pair of derivatives costs `(E/m)²` (eq. (3.5)). In the linear equation, divided by the
  Einstein term, the `n`-th correction is therefore `ℓ_P² ℓ_m^{2(n-1)} s^n` with `ℓ_m = ħ/(m c)`.
  The leading suppression is `(E/E_P)²`, but the series is controlled only below the scale `m`.
* For the photon the scale is not the Planck energy. Its linear higher-derivative terms are
  vacuum-polarization (Uehling-type) terms `F (□/m²)^n F` with the electron mass (Burgess 2004,
  Section 3.2.1, eq. (3.8) with `n = 1`). Euler-Heisenberg terms are quartic in `F` and do not enter
  a linear equation. So the photon theorems take a general scale; the Planck specialization is for
  gravity only. The TODO wording "suppressed by powers of the energy over the Planck energy" is
  right for gravity at energies below `m` and must say so.
* Non-analytic terms. The leading quantum corrections that Donoghue 1994 computes come from
  "nonlocal/nonanalytic contributions" (abstract, arXiv gr-qc/9405057). They are covered by M1, M2
  and `low_energy_limit` (arbitrary functions of `k²`), not by the series bounds of M3, which need
  `Local`.

Named inputs after the plan (each a `Prop` def, each no stronger than its source):

1. `Covariant` (spin 2) and `Covariant1` (spin 1): for one wave, the equation is a sum of the
   covariant structures with coefficients that depend on `k` only through `k·k` (arbitrary
   functions). This is the old box minus the derivative count, and minus locality. Sources:
   Weinberg 1979 (Physica A 96, 327; already in `sources.js`), the effective-Lagrangian logic of
   writing every term the symmetries allow; Donoghue 1994, Section 3, eq. (14); Burgess 2004,
   Section 3.1, eq. (3.1). Both sources write an infinite series ("+ ..."), which this allows.
   Optional M4 proves its fixed-`k` part. Every headline theorem of M1 and M2 takes it.
2. `ReciprocalOp` (the equation comes from an action; Feynman 1995 Sections 3.5 to 3.7, already
   `feynman1995` in `sources.js`). Both EFT sources write an action (eq. (14), eq. (3.1)), so this
   is no stronger than them. This is the same input as `Reciprocity.Reciprocal a b c d e` of the
   connect job: when `Reciprocity` is installed, `Reciprocal` is defined through `ReciprocalOp`
   (or, if it is already installed as drafted, `reciprocal_iff_op` proves the equivalence), so the
   map lists one named input. `FixesExchangeBelow Λ²` is offered as the alternative, see M2.
3. `SimplePole A`: `A 0 ≠ 0`. The energy expansion of gravity starts at two derivatives (Donoghue
   1994, Section 3, the sentence before eq. (23)). Used only in the low-energy theorems.
4. `Local a A R`: below `|k²| < R`, the coefficient function `A` is the sum of its derivative series
   `Σ a_n s^n`. Sources: Donoghue 1994, eq. (14); Burgess 2004, eq. (3.1) (the local terms of the
   effective action). Used only in the explicit bounds of M3. Polynomials meet it for every `R`
   (`local_of_polynomial`).
5. `PlanckSized Cb ℓP² ℓm² a b`: for every `n`, `|a (n+1)| ≤ Cb ℓP² ℓm^{2n} |a 0|` and
   `|b n| ≤ Cb ℓP² ℓm^{2n} |a 0|`. The `n = 0` part (curvature-squared) is Donoghue 1994, eq. (23)
   and Burgess 2004, Section 3.2; the `n ≥ 1` part with the second length is Burgess 2004,
   eqs. (3.1) and (3.5). With `ℓm = 0` it says there is nothing past curvature-squared. Used only
   for explicit bounds; the scaling limit needs no size assumption.

Conservation of the source is not a new input: it is the hypothesis `hcons` already used by
`Forces.only_einstein` and supplied by the `charge`/`equivalence` boxes.

### How this differs from the literature (a better proof, where it is one)

* van Nieuwenhuizen 1973 classifies quadratic Lagrangians for a symmetric tensor with the spin
  projector basis and shows the linear Einstein Lagrangian is the unique ghost-free massless one.
  This plan does not use projectors or positivity: it works with the field equation at one wave
  vector, reads off linear relations with three test fields at `k_s`, and gets the two-structure
  theorem (b) for arbitrary coefficient functions, so at every derivative order and for nonlocal
  terms too. Positivity is not needed for the low-energy statement.
* Donoghue 1994 and Burgess 2004 argue the suppression by power counting. Here it is an exact
  closed form for the exchange (c), with an explicit two-scale error bound, a proof that the
  correction has no massless pole, and its first-order term as the contact term.
* Feynman 1995 derives invariance under changes of coordinates from an action for the
  two-derivative equation; M2 runs the same argument for an arbitrary linear operator, so it holds
  at every order.

## 2. Published sources (each checked)

* Donoghue, "General relativity as an effective field theory: The leading quantum corrections",
  Phys. Rev. D 50, 3874 (1994), https://doi.org/10.1103/PhysRevD.50.3874, arXiv gr-qc/9405057.
  Crossref confirms authors, year, pages 3874-3888. Read in full text: Section 3, eq. (14) (action
  with `c1 R² + c2 Rμν Rμν` and higher terms), the statement that higher powers of `R` have
  essentially no experimental constraints, the bound `c1, c2 ≤ 10^74`, and eq. (23)
  (`1 + κ² q² c_i ≈ 1 + q²/Λ²_grav` with `κ² = 32πG`). The abstract names the nonlocal/nonanalytic
  contributions (checked on arXiv). Already `donoghue1994` in `sources.js`.
* Burgess, "Quantum Gravity in Everyday Life: General Relativity as an Effective Field Theory",
  Living Rev. Relativity 7, 5 (2004), https://doi.org/10.12942/lrr-2004-5, arXiv gr-qc/0311082.
  Crossref confirms. Read in full text: Section 3.1 eq. (3.1) (terms past curvature-squared with
  `1/m²`); eq. (3.5) (each extra derivative pair costs `(E/m)²`); Section 3.2 (one curvature-squared
  vertex suppressed by `(E/Mp)²`, `Mp⁻² = 8πG`); Section 3.2.1 eq. (3.8) (photon terms with the
  electron mass); Section 4.1.2 (at one curvature-squared vertex only a `δ³(r)` contact potential;
  eq. (4.7) shows the new pole of the exact propagator). Already `burgess2004` in `sources.js`.
* van Nieuwenhuizen, "On ghost-free tensor Lagrangians and linearized gravitation", Nucl. Phys. B
  60, 478 (1973), https://doi.org/10.1016/0550-3213(73)90194-6. Crossref confirms title, author,
  pages 478-492, January 1973. OSTI abstract: the linear Einstein and Fierz-Pauli Lagrangians are
  unique for spin two. Used only for the comparison above. New entry `nieuwenhuizen1973`.
* Feynman, Morinigo, Wagner, Feynman Lectures on Gravitation (1995), Sections 3.5 to 3.7,
  https://doi.org/10.1201/9780429502859 (already `feynman1995`; the polarization job checked it).
* Weinberg, "Phenomenological Lagrangians", Physica A 96, 327 (1979) (already `weinberg1979`).

Not used, because the content could not be read: Stelle 1977 (Phys. Rev. D 16, 953) and Stelle 1978
(Gen. Rel. Grav. 9, 353). Both DOIs resolve on Crossref, but the papers and abstracts are behind
paywalls, so the claim about the extra massive modes is cited to Burgess eq. (4.7) only.

## 3. What the plan builds on

* `Forces` (all reused, nothing re-proved): `candidate`, `candidate1`, `divergence`, `pureGauge`,
  `einstein-equation-from-action`, `einstein_eq_candidate`, `conserved_iff`, `gauge_invariant_iff`,
  `spin_two_equation_unique`, `only_einstein`, `einstein_passes`, `maxwell_unique`,
  `maxwell_field_strength`, the test data `tK`, `tH11`, `tH12`, `tH22` and their `_symm` lemmas,
  `forall_fin4`, `vec4_0`..`vec4_3`, `sgn_0`..`sgn_3`, `eta_00`..`eta_32`, `ksq`, `kdot`, `contract`
  (`Σ sgn i k i h i ν`), `contract2`, `tr` (`Σ sgn i h i i`).
* `Scales`: `suppression_identity` (`(Għ/c³)/(ħc/E)² = E²/(ħc⁵/G)`), `planck_length_exponents`
  (generalized in M3), `planck_energy_value`, `lhc_suppression_value`
  (`1.2e-30 < (13600 GeV)²/E_P² < 1.3e-30`).
* `DerivativeExpansion` (untracked, another session's): `correction`, `error_bound`,
  `two_derivative_error`. It proves the abstract one-scale geometric bound
  `‖Σ q^{n+1} A_n x‖ ≤ C‖x‖ q/(1-q)` for operators on a normed space, but does not say which
  operators. M3 supplies the concrete operator family and the two-scale form. M3 does not call
  `error_bound`, because the reduction divides by `a 0`, `ℓP²` and `ℓm²`, and Lean's `x/0 = 0`
  breaks it when any is zero. Instead M3 uses the same two Mathlib lemmas directly
  (`HasSum.norm_le_of_bounded` and `hasSum_geometric_of_lt_one`), five lines, on the scalar series.
  The map lists both: `error_bound` is the abstract statement, `coefficient_error` its two-scale
  scalar instance. This is said in the docstring of `coefficient_error`; no new abstract series
  bound is added.
* Polarization drafts in `/private/tmp/claude-501/s/751541517647/scratchpad/connect/polarization/`
  (`Reciprocity.lean`, compiled; `FixedExchange.lean`, compiled and reviewed). Not installed yet.
  Reused: `pair`, `Conserved`, `eq_zero_of_pair`, `pair_pureGauge`, `pair_unit`, `pair_einstein`,
  `tr_einstein`, `einstein_exchange`, `Reciprocal`, `gauge_of_reciprocal`, `staticMode`,
  `tH22_conserved`. If that job installs `Reciprocity` first, M2 imports it; otherwise M2 carries
  `pair`, `Conserved`, `eq_zero_of_pair` and `pair_pureGauge` and the connect job imports them from
  here. Either way only one copy lands in `lean/FromAxioms`. Proposed change to `Reciprocity` on
  install: define `ReciprocalOp` there and `Reciprocal a b c d e := ∀ k, ReciprocalOp (candidate a
  b c d e k)` (its proofs change only by an unfold).
* `FieldLinks.polarization_shift_fixes_no_equation`: unchanged; still the reason the
  `polarization-shift>linearized-einstein-equation` arrow goes.
* Mathlib: `HasSum.norm_le_of_bounded`, `hasSum_geometric_of_lt_one`, `HasSum.mul_left`,
  `hasSum_nat_add_iff'`, `hasSum_sum_of_ne_finset_zero`, `Polynomial.eval_eq_sum_range`,
  `Polynomial.continuous`, `squeeze_zero'`, `Polynomial.eq_of_infinite_eval_eq` (only for the
  polynomial corollary of `gauge_of_fixes_exchange_below`).
* Not touched: `Curvature` (the `einstein-tensor-linearization` box keeps its theorems), `Gauge`, `ModeCount`,
  `Landauer` (unrelated).

Proof technique for every "iff": at the wave `k_s = ![(1 - s)/2, (1 + s)/2, 0, 0]`, with `E =
Σ k_i² > 0`, the test fields are, for conservation, `tH22` (gives `s f₂ + f₃ = 0`), the mixed field
`h_{2μ} = h_{μ2} = sgn μ · k μ` for `μ = 0, 1` (gives `f₀ + s f₁ = 0`) and
`Ksgn_{μν} = sgn μ k μ · sgn ν k ν` (gives `f₁ + f₄ + s f₅ = 0`); for coordinate changes,
`ξ = e₀, e₁, e₂`. The rank of each system is exactly 3 at `s = 0, 1/3, -2, 1` (checked). Per-entry
identities use the `forall_fin4` / `simp only [...]` / `ring` pattern of `Forces`. Batch the
compiles: one `leanc.sh --olean` per milestone.

## 4. Milestones

Files go to `lean/drafts/two-derivatives/` until reviewed, then to `lean/FromAxioms/`.

### M1 `AllOrders.lean`: every derivative order, one wave (about 6 hours)

```lean
import FromAxioms.Forces
namespace FromAxioms.AllOrders
open FromAxioms.Forces

abbrev Sym := Fin 4 → Fin 4 → ℝ
def IsSym (h : Sym) : Prop := ∀ μ ν, h μ ν = h ν μ

/-- Spin 1, one wave: `f A + g k (k·A)`. -/
def vecEq (f g : ℝ) (k A : Fin 4 → ℝ) (μ : Fin 4) : ℝ := f * A μ + g * (k μ * kdot k A)
/-- Spin 2, one wave: the six covariant structures. -/
def symEq (f : Fin 6 → ℝ) (k : Fin 4 → ℝ) (h : Sym) (μ ν : Fin 4) : ℝ :=
  f 0 * h μ ν + f 1 * (k μ * contract k h ν + k ν * contract k h μ)
  + f 2 * (k μ * k ν * tr h) + f 3 * (eta μ ν * tr h)
  + f 4 * (eta μ ν * contract2 k h) + f 5 * (k μ * k ν * contract2 k h)

/-- Named input: covariant, coefficients depend on `k` only through `k·k`. -/
def Covariant1 (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  ∃ F G : ℝ → ℝ, ∀ k A μ, K k A μ = vecEq (F (ksq k)) (G (ksq k)) k A μ
def Covariant (K : (Fin 4 → ℝ) → Sym → Sym) : Prop :=
  ∃ f : Fin 6 → ℝ → ℝ, ∀ k h μ ν, K k h μ ν = symEq (fun i => f i (ksq k)) k h μ ν

/-- The linearized R² term, four derivatives. -/
def scalarMode (k : Fin 4 → ℝ) (h : Sym) (μ ν : Fin 4) : ℝ :=
  (k μ * k ν - ksq k * eta μ ν) * (contract2 k h - ksq k * tr h)
/-- One wave for every value of `k·k`, null at `s = 0`. -/
def waveAt (s : ℝ) : Fin 4 → ℝ := ![(1 - s) / 2, (1 + s) / 2, 0, 0]
theorem ksq_waveAt (s) : ksq (waveAt s) = s
theorem waveAt_ne_zero (s) : waveAt s ≠ 0

theorem candidate_eq_symEq (a b c d e : ℝ) (k h μ ν) :
    candidate a b c d e k h μ ν = symEq ![a * ksq k, b, c, d * ksq k, e, 0] k h μ ν
theorem divergence_symEq (f k h) (hs : IsSym h) (ν) :
    divergence k (symEq f k h) ν = (f 0 + ksq k * f 1) * contract k h ν
      + (f 1 + f 4 + ksq k * f 5) * (k ν * contract2 k h)
      + (ksq k * f 2 + f 3) * (k ν * tr h)

-- per wave, at `waveAt s` (lemmas)
theorem conserved_at_iff (f : Fin 6 → ℝ) (s : ℝ) :
    (∀ h, IsSym h → ∀ ν, divergence (waveAt s) (symEq f (waveAt s) h) ν = 0) ↔
      f 0 + s * f 1 = 0 ∧ f 1 + f 4 + s * f 5 = 0 ∧ s * f 2 + f 3 = 0
theorem gauge_at_iff (f : Fin 6 → ℝ) (s : ℝ) :
    (∀ ξ μ ν, symEq f (waveAt s) (pureGauge (waveAt s) ξ) μ ν = 0) ↔
      f 0 + s * f 1 = 0 ∧ f 1 + f 2 + s * f 5 = 0 ∧ f 3 + s * f 4 = 0
theorem conserved_vec_at_iff (f g s : ℝ) :
    (∀ A, ∑ μ, sgn μ * waveAt s μ * vecEq f g (waveAt s) A μ = 0) ↔ f + s * g = 0

/-- **All orders, spin 1.** -/
theorem maxwell_all_orders (K) (hcov : Covariant1 K)
    (hcons : ∀ k A, ∑ μ, sgn μ * k μ * K k A μ = 0) :
    ∃ G : ℝ → ℝ, ∀ k A μ, K k A μ = -(G (ksq k)) * candidate1 1 (-1) k A μ
theorem no_photon_mass (K) (hcov : Covariant1 K) (hcons : ...) :
    ∀ k A μ, ksq k = 0 → ... -- equivalently F 0 = 0 for the coefficients of hcov

/-- **All orders, spin 2.** Conserved and blind to changes of coordinates iff Einstein's
operator times a function of `k·k` plus the R² operator times a function of `k·k`. -/
theorem einstein_all_orders (K) (hcov : Covariant K)
    (hcons : ∀ k h, IsSym h → ∀ ν, divergence k (K k h) ν = 0)
    (hgauge : ∀ k ξ μ ν, K k (pureGauge k ξ) μ ν = 0) :
    ∃ A B : ℝ → ℝ, ∀ k h, IsSym h → ∀ μ ν,
      K k h μ ν = A (ksq k) * candidate 1 (-1) 1 (-1) 1 k h μ ν + B (ksq k) * scalarMode k h μ ν
/-- The converse: every such operator is covariant, conserved and blind to coordinates. -/
theorem einstein_all_orders_passes (A B : ℝ → ℝ) : Covariant (fun k h μ ν => A (ksq k) * E k h μ ν
    + B (ksq k) * scalarMode k h μ ν) ∧ (conserved) ∧ (gauge)
/-- Polynomial corollary: polynomial coefficients give polynomial `A = -f₁`, `B = f₅`. -/
theorem einstein_all_orders_poly (P : Fin 6 → Polynomial ℝ) ... : ∃ A B : Polynomial ℝ, ...

theorem scalarMode_passes :            -- witness: S is conserved and gauge invariant
    (∀ k h, IsSym h → ∀ ν, divergence k (scalarMode k h) ν = 0) ∧
      ∀ k ξ μ ν, scalarMode k (pureGauge k ξ) μ ν = 0
/-- The exact two-derivative form is a restriction: S is in no five-number candidate. -/
theorem scalarMode_not_two_derivative :
    ¬ ∃ a b c d e : ℝ, ∀ k h, IsSym h → ∀ μ ν, scalarMode k h μ ν = candidate a b c d e k h μ ν
```

Proof of `einstein_all_orders`: unpack `hcov` to `f`; at each `s` apply `conserved_at_iff` and
`gauge_at_iff` at `waveAt s`; put `A s = -f 1 s`, `B s = f 5 s`; then per entry
`symEq f k h = A E + B S` is `ring` after substituting the six relations at `s = ksq k`. The
relations at `waveAt s` transfer to every `k` because `symEq` depends on `k` only through the
explicit `k` and `f (ksq k)`. Witnesses: Einstein (`A = 1, B = 0`) and Einstein plus R² (`A = 1,
B = 1`) meet all three hypotheses (`einstein_all_orders_passes`, `Forces.einstein_passes`,
`scalarMode_passes`); Maxwell (`G = -1`) for spin 1. Proof of `scalarMode_not_two_derivative`:
compare at `k = tK` and `k = 2 • tK` with `h = tH22`: `S` scales as `t⁴`, every candidate as `t²`
(`1 = a + d` against `16 = 4(a + d)`).

### M2 `AllOrdersExchange.lean`: exchange, reciprocity, and the exchange input (about 7 hours)

```lean
import FromAxioms.AllOrders
import FromAxioms.Reciprocity   -- or carried helpers, see Section 3
namespace FromAxioms.AllOrders

theorem tr_scalarMode (k h) : tr (scalarMode k h) = -3 * ksq k * (contract2 k h - ksq k * tr h)
theorem pair_scalarMode {k T'} (hs : IsSym T') (hT : Conserved k T') (h) :
    pair T' (scalarMode k h) = -(ksq k) * tr T' * (contract2 k h - ksq k * tr h)

/-- **The exchange at every order.** -/
theorem exchange_all_orders {k : Fin 4 → ℝ} {A B : ℝ} {T T' h : Sym}
    (hs' : IsSym T') (hT' : Conserved k T')
    (heq : ∀ μ ν, A * candidate 1 (-1) 1 (-1) 1 k h μ ν + B * scalarMode k h μ ν = T μ ν)
    (hD : 2 * A - 3 * ksq k * B ≠ 0) :
    ksq k * A * pair T' h
      = (pair T' T - 1 / 2 * tr T' * tr T)
        - tr T' * tr T * (ksq k * B) / (2 * (2 * A - 3 * ksq k * B))

/-- Spin 1: `-g (k·k) (J'·A) = J'·J` for a conserved `J'`, so `J'·A = -J'·J/(k² g)`. -/
theorem photon_exchange_all_orders {k J J' A : Fin 4 → ℝ} {g : ℝ} (hJ' : kdot k J' = 0)
    (heq : ∀ μ, -g * candidate1 1 (-1) k A μ = J μ) :
    -g * ksq k * kdot J' A = kdot J' J

/-- Named input: the equation is reciprocal, as one from a quadratic action is. -/
def ReciprocalOp (K : Sym → Sym) : Prop :=
  ∀ h h', IsSym h → IsSym h' → pair h' (K h) = pair h (K h')
theorem reciprocal_iff_op (a b c d e : ℝ) :   -- only if Reciprocity is installed as drafted
    Reciprocity.Reciprocal a b c d e ↔ ∀ k, ReciprocalOp (candidate a b c d e k)
theorem gauge_of_reciprocal_op {k : Fin 4 → ℝ} {K : Sym → Sym} (hsym : ∀ h, IsSym h → IsSym (K h))
    (hcons : ∀ h, IsSym h → Conserved k (K h)) (hrec : ReciprocalOp K) (ξ : Fin 4 → ℝ) :
    K (pureGauge k ξ) = 0
/-- Per wave: `pair h' (symEq f k h) - pair h (symEq f k h') = (f 2 - f 4) ·
((k h' k) tr h - tr h' (k h k))`; the witnesses `h = eta`, `h' = Ksgn` give the bracket
`4 (Σ k_i²)² - (k·k)² > 0`. -/
theorem reciprocal_symEq_iff (f : Fin 6 → ℝ) {k : Fin 4 → ℝ} (hk : k ≠ 0) :
    ReciprocalOp (symEq f k) ↔ f 2 = f 4
/-- **All orders from an action.** The headline input pair of the box. -/
theorem einstein_all_orders_of_reciprocal (K) (hcov : Covariant K)
    (hcons : ∀ k h, IsSym h → ∀ ν, divergence k (K k h) ν = 0)
    (hrec : ∀ k, ReciprocalOp (K k)) :
    ∃ A B : ℝ → ℝ, ∀ k h, IsSym h → ∀ μ ν, K k h μ ν = A (ksq k) * E k h μ ν
      + B (ksq k) * scalarMode k h μ ν

/-- The exchange input, below a cutoff. -/
def FixesExchangeBelow (Λsq : ℝ) (K : (Fin 4 → ℝ) → Sym → Sym) : Prop :=
  ∀ k h₁ h₂ T', ksq k ≠ 0 → |ksq k| < Λsq → IsSym h₁ → IsSym h₂ → IsSym T' → Conserved k T' →
    K k h₁ = K k h₂ → pair T' h₁ = pair T' h₂
theorem gauge_of_fixes_exchange_below {Λsq : ℝ} (K) (hcov : Covariant K) (hcons : ...)
    (hfix : FixesExchangeBelow Λsq K) :
    ∀ k ξ μ ν, ksq k ≠ 0 → |ksq k| < Λsq → K k (pureGauge k ξ) μ ν = 0
theorem gauge_of_fixes_exchange_below_poly ...   -- polynomial coefficients: at every k
theorem no_scalar_pole_of_fixes_exchange {Λsq} {A B : ℝ → ℝ}
    (hfix : FixesExchangeBelow Λsq (fun k h μ ν => A (ksq k) * E k h μ ν
      + B (ksq k) * scalarMode k h μ ν))
    {s : ℝ} (hs : s ≠ 0) (hsΛ : |s| < Λsq) : 2 * A s - 3 * s * B s ≠ 0
theorem no_zero_of_fixes_exchange ... : A s ≠ 0   -- same hypotheses
theorem exact_fixes_exchange_forbids_r_squared {a b : ℝ} (ha : a ≠ 0)
    (hfix : ∀ Λsq, FixesExchangeBelow Λsq (fun k h μ ν => a * E k h μ ν + b * scalarMode k h μ ν)) :
    b = 0
theorem fixes_exchange_below_of_no_pole {Λsq} {A B : ℝ → ℝ}
    (hA : ∀ s, s ≠ 0 → |s| < Λsq → A s ≠ 0)
    (hD : ∀ s, s ≠ 0 → |s| < Λsq → 2 * A s - 3 * s * B s ≠ 0) :
    FixesExchangeBelow Λsq (fun k h μ ν => A (ksq k) * E k h μ ν + B (ksq k) * scalarMode k h μ ν)
theorem exists_fixes_exchange_below {A B : ℝ → ℝ} (hpole : SimplePole A)
    (hAc : ContinuousAt A 0) (hBc : Filter.Tendsto (fun s => s * B s) (nhds 0) (nhds 0)) :
    ∃ Λsq, 0 < Λsq ∧ FixesExchangeBelow Λsq (fun k h μ ν => A (ksq k) * E k h μ ν
      + B (ksq k) * scalarMode k h μ ν)
theorem r_squared_fixes_exchange_below :   -- witness
    FixesExchangeBelow (2 / 3) (fun k h μ ν => E k h μ ν + scalarMode k h μ ν)
```

`SimplePole` (`def SimplePole (A : ℝ → ℝ) : Prop := A 0 ≠ 0`) is defined in this file, because
`exists_fixes_exchange_below` uses it. Proofs:

* `fixes_exchange_below_of_no_pole` is `exchange_all_orders` with `T = 0` for `h = h₁ - h₂`:
  `s A (T'·h) = 0` and `s A ≠ 0`. The hypothesis `A s ≠ 0` is needed: where `A(s₀) = 0` the
  operator is `B S`, and `h = tH22 - η/3` is in the kernel of `S` at `k = t • tK` with
  `tH22·h = 2/3 ≠ 0` (checked). So the cutoff is the first zero of `A(s)` or of `2A(s) - 3sB(s)`.
* `exists_fixes_exchange_below`: `2A - 3sB → 2A(0) ≠ 0` and `A → A(0) ≠ 0`, so both are nonzero on
  some `|s| < Λ²` (`Metric.continuousAt_iff`-style epsilon argument).
* `gauge_of_fixes_exchange_below` generalizes `staticMode`: in the conserved family let
  `Δ = f₂ + f₁ + s f₅` (the failure of the gauge condition) and `Y = 2 f₁ + 4 f₂ + s f₅`. Then
  `h₀ = sΔ η - Y kk` solves the equation with no source, and a conserved `T'` with `k T' k = 0`
  feels it by `sΔ tr T'` (checked; it reduces to `staticMode` at `tK`). With `T' = tH22` this forces
  `Δ(s) = 0`. For `s > 0` use `k = t • tK`; for `s < 0` use the timelike `k = t • ![1, 0, 0, 0]`,
  where `tH22` is still conserved with trace 1 and `k tH22 k = 0` (checked). The polynomial
  corollary extends `Δ = 0` to all `s` by `Polynomial.eq_of_infinite_eval_eq`.
* `no_scalar_pole_of_fixes_exchange`: with `Δ = 0`, `K(η) = (2A - 3sB)(kk - sη)` (checked), so when
  `2A = 3sB` the field `η` and `0` have the same source while `tH22·η = 1`. Both signs of `s` are
  needed (the pole `2a/(3b)` is negative when `a`, `b` have opposite signs), so the same two wave
  vectors as above are used. `no_zero_of_fixes_exchange` uses `tH22 - η/3` in the same way.
* `r_squared_fixes_exchange_below`: `A = 1`, `B = 1`: `A ≠ 0` and `2 - 3s ≠ 0` for `|s| < 2/3`.

Finding for the connect job: `FixesExchange` as drafted (every `k` off the light cone) is fine inside
the two-derivative family, but at higher order it is stronger than the physics: it forbids the R²
term with constant coefficients. If the box carries an exchange input it must be
`FixesExchangeBelow`. `ReciprocalOp` needs no cutoff and has a published source, so this plan
recommends it as the named input and proves `FixesExchangeBelow` as a consequence below the first
zero of `A` and of `2A - 3sB` (`fixes_exchange_below_of_no_pole`), and for some `Λ² > 0` under
`SimplePole` (`exists_fixes_exchange_below`).

### M3 `LowEnergy.lean`: two derivatives dominate (about 8 hours)

```lean
import FromAxioms.AllOrdersExchange
import FromAxioms.Scales
namespace FromAxioms.AllOrders

/-- Named input: below `R`, `A` is the sum of its derivative series. -/
def Local (a : ℕ → ℝ) (A : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ s, |s| < R → HasSum (fun n => a n * s ^ n) (A s)
/-- Named input: two scales. Curvature-squared terms at the Planck length, each further pair
of derivatives at the length `ℓm` of the lightest heavy particle. -/
def PlanckSized (Cb ℓPsq ℓmsq : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ n, |a (n + 1)| ≤ Cb * ℓPsq * ℓmsq ^ n * |a 0| ∧ |b n| ≤ Cb * ℓPsq * ℓmsq ^ n * |a 0|

theorem local_of_polynomial (P : Polynomial ℝ) (R : ℝ) : Local P.coeff P.eval R

/-- **Scaling.** Shrink every momentum by `t`: divided by `t²`, the equation tends to `A(0)`
times Einstein's. No size assumption; holds for non-analytic `B` such as `log |s|`. -/
theorem low_energy_limit {A B : ℝ → ℝ} (hA : ContinuousAt A 0)
    (hB : Filter.Tendsto (fun s => s * B s) (nhds 0) (nhds 0)) (k : Fin 4 → ℝ) (h : Sym) (μ ν) :
    Filter.Tendsto (fun t : ℝ => (A (ksq (t • k)) * E (t • k) h μ ν
        + B (ksq (t • k)) * scalarMode (t • k) h μ ν) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (A 0 * E k h μ ν))
theorem maxwell_low_energy_limit {G : ℝ → ℝ} (hG : ContinuousAt G 0) (k A μ) : ...  -- -G 0 · Maxwell

/-- Two-scale bound, with `qP = ℓP² |s|`, `qm = ℓm² |s| < 1`. The scalar two-scale instance of
`DerivativeExpansion.error_bound`, proved directly to avoid dividing by zero. -/
theorem coefficient_error {Cb ℓPsq ℓmsq R s : ℝ} {a b : ℕ → ℝ} {A B : ℝ → ℝ}
    (hA : Local a A R) (hB : Local b B R) (hP : PlanckSized Cb ℓPsq ℓmsq a b)
    (hl : 0 ≤ ℓPsq) (hm : 0 ≤ ℓmsq) (hsR : |s| < R) (hq : ℓmsq * |s| < 1) :
    |A s - a 0| ≤ Cb * |a 0| * (ℓPsq * |s|) / (1 - ℓmsq * |s|) ∧
      |s * B s| ≤ Cb * |a 0| * (ℓPsq * |s|) / (1 - ℓmsq * |s|)

/-- **The exchange at low energy.** `x = Cb qP / (1 - qm)`, `x ≤ 1/4`. -/
theorem graviton_exchange_low_energy {Cb ℓPsq ℓmsq R : ℝ} {a b : ℕ → ℝ} {A B : ℝ → ℝ}
    (hA : Local a A R) (hB : Local b B R) (hpole : SimplePole A) (hP : PlanckSized Cb ℓPsq ℓmsq a b)
    (hl : 0 ≤ ℓPsq) (hm : 0 ≤ ℓmsq) {k : Fin 4 → ℝ} {T T' h : Sym}
    (hs' : IsSym T') (hT' : Conserved k T') (hsR : |ksq k| < R) (hq : ℓmsq * |ksq k| < 1)
    (heq : ∀ μ ν, A (ksq k) * E k h μ ν + B (ksq k) * scalarMode k h μ ν = T μ ν)
    (hx : Cb * (ℓPsq * |ksq k|) / (1 - ℓmsq * |ksq k|) ≤ 1 / 4) :
    |ksq k * a 0 * pair T' h - (pair T' T - 1 / 2 * tr T' * tr T)|
      ≤ 2 * (Cb * (ℓPsq * |ksq k|) / (1 - ℓmsq * |ksq k|))
          * (|pair T' T - 1 / 2 * tr T' * tr T| + |tr T' * tr T|)

/-- **No massless pole in the correction.** It is bounded near `k·k = 0`. -/
theorem correction_no_massless_pole {A B : ℝ → ℝ} (hpole : SimplePole A)
    (hAc : ContinuousAt A 0) (hBc : ∃ M δ, 0 < δ ∧ ∀ s, |s| < δ → |B s| ≤ M) (N D : ℝ) :
    ∃ M s₀, 0 < s₀ ∧ ∀ s, s ≠ 0 → |s| ≤ s₀ →
      |(N - D * (s * B s) / (2 * (2 * A s - 3 * s * B s))) / (s * A s) - N / (s * A s)| ≤ M
/-- **First order: the contact term.** The correction is `-D B(0)/(4 A(0)²)` up to `O(|s|)`. -/
theorem correction_first_order {Cb ℓPsq ℓmsq R : ℝ} {a b : ℕ → ℝ} {A B : ℝ → ℝ}
    (hA : Local a A R) (hB : Local b B R) (hpole : SimplePole A)
    (hP : PlanckSized Cb ℓPsq ℓmsq a b) (hl : 0 ≤ ℓPsq) (hm : 0 ≤ ℓmsq) (hR : 0 < R) (D : ℝ) :
    ∃ M s₀, 0 < s₀ ∧ ∀ s, |s| ≤ s₀ →
      |-D * B s / (2 * A s * (2 * A s - 3 * s * B s)) - (-D * b 0 / (4 * a 0 ^ 2))| ≤ M * |s|

theorem length_power_exponents (m a b d : ℚ) :
    (3 * a + 2 * b + d = m ∧ -a + b = 0 ∧ -2 * a - b - d = 0) ↔
      (a = m / 2 ∧ b = m / 2 ∧ d = -3 * m / 2)
theorem planck_suppression {G ħ c E s : ℝ} (hG hh hc hE) (hs : |s| ≤ (E / (ħ * c)) ^ 2) :
    (G * ħ / c ^ 3) * |s| ≤ E ^ 2 / (ħ * c ^ 5 / G)        -- Scales.suppression_identity
/-- At 13600 GeV, with `ℓP² = G ħ / c³`, the heavy scale above `√2 · 13.6 TeV`
(`ℓm² |s| ≤ 1/2`) and `Cb ≤ 10^28`: `x ≤ 2 Cb qP < 2.6e-30 · Cb`, so the error is below
`5.2e-30 · Cb · (|N| + |D|)`. From `Scales.lhc_suppression_value`. -/
theorem lhc_exchange_correction : ...

theorem photon_exchange_low_energy ...  -- general scale (electron mass), one-scale form of the above

/-- Witness: Einstein plus Planck-size curvature-squared and heavy-scale higher terms. -/
theorem planck_example (ℓPsq ℓmsq : ℝ) (hl : 0 ≤ ℓPsq) (hm : 0 ≤ ℓmsq) :
    let A : Polynomial ℝ := 1 + Polynomial.C ℓPsq * Polynomial.X
      + Polynomial.C (ℓPsq * ℓmsq) * Polynomial.X ^ 2
    let B : Polynomial ℝ := Polynomial.C ℓPsq + Polynomial.C (ℓPsq * ℓmsq) * Polynomial.X
    SimplePole A.eval ∧ PlanckSized 1 ℓPsq ℓmsq A.coeff B.coeff
/-- Witness for `graviton_exchange_low_energy`: `k = t • tK`, `T' = tH22`, `h = tH11`,
`T := A E h + B S h` for the polynomials of `planck_example`, and `t` small enough for `hx`. -/
theorem graviton_exchange_witness ...
```

Proofs and remarks:

* `coefficient_error`: `A s - a 0` has sum `Σ a (n+1) s^(n+1)` (`hasSum_nat_add_iff'`), each term
  bounded by `Cb |a 0| qP qm^n`; `HasSum.norm_le_of_bounded` with
  `(hasSum_geometric_of_lt_one _ hq).mul_left`. For `s B s` use `HasSum.mul_left s` and the bound
  on `b n`. No division, so `a 0 = 0`, `ℓP² = 0` and `ℓm² = 0` are all allowed and no `SimplePole`
  is needed.
* `graviton_exchange_low_energy`: with `α = (A(s) - a 0)/a 0`, `|α| ≤ x`, `|s B / A| ≤ x/(1 - x)`,
  `2 - 5x ≥ 3/4`; the constant 2 is generous (the actual constants are 4/3 and 8/9).
* `low_energy_limit`: the `B` term is `t² B(t² s) S(k)`; for `s = 0` it is `t² B(0) S(k)`, for
  `s ≠ 0` it is `(t² s B(t² s))/s · S(k)`; both tend to 0. Polynomials meet both hypotheses by
  `Polynomial.continuous`.
* `correction_no_massless_pole` only says there is no pole at `s = 0`. The exact correction has a
  pole where `2A = 3sB`, a massive scalar, so it is a Yukawa term of range about `ℓP`, not
  `δ³(r)`. `correction_first_order` gives the constant that Burgess 2004, Section 4.1.2 obtains at
  one curvature-squared vertex; that constant, and only it, is the contact term. Proof: by
  `coefficient_error`, `|A s - a 0| ≤ M₁|s|` and `|B s - b 0| ≤ M₂|s|` near 0 (the `B` bound is
  the same series argument shifted by one), then the quotient is Lipschitz near 0 because
  `A(0) ≠ 0`.
* Normalization: `PlanckSized` uses `ℓP² = Għ/c³` (as `Scales`). Donoghue's eq. (23) has
  `κ² = 32πG`, so `Cb = 32π |c_i|`; Burgess has `Mp⁻² = 8πG`. Coefficients of order one therefore
  mean `Cb` of order 10 to 100, not `Cb ≤ 1`. `lhc_exchange_correction` keeps `Cb` as a factor of
  the result and claims no value for it.
* `lhc_exchange_correction` needs the heavy scale above the LHC energy (`ℓm² |s| ≤ 1/2`). With the
  electron as the heavy particle this fails, and then the theorem says nothing: below the electron
  mass one must use the effective theory with the electron kept, which is non-analytic. The box
  text says so.

### M4 (optional) `CovariantForm.lean`: the six structures from rotations (about 7 hours)

At the static wave vector `tK`, a linear map on symmetric tables that commutes with the three
generators fixing `tK` (the rotation in the `y z` plane and the boosts in the `t y` and `t z`
planes, acting by `h ↦ J h + h Jᵀ` with the metric) equals `symEq f tK` for six numbers `f`. The
count matches the commutant of `1 ⊕ 1 ⊕ 3 ⊕ 5` under `so(1,2)`: `2² + 1 + 1 = 6`. The same for
vectors gives two numbers. Real generator matrices are written fresh (`Spin.J1` and friends are
complex). This proves the fixed-`k` half of `Covariant`; that the six numbers depend on `k` only
through `k·k` stays the named input (covariance across wave vectors).

```lean
theorem covariant_at_static (K : Sym →ₗ[ℝ] Sym) (hK : ∀ J ∈ stabGens, ∀ h, K (act J h) = act J (K h))
    (hsym : ∀ h, IsSym h → IsSym (K h)) : ∃ f : Fin 6 → ℝ, ∀ h, IsSym h → K h = symEq f tK h
theorem symEq_covariant_at_static (f) : ∀ J ∈ stabGens, ∀ h, symEq f tK (act J h) = act J (symEq f tK h)
```

Hours: M1 6, M2 7, M3 8, M4 7 (optional). Core total about 21.

## 5. Risks

* The ansatz is still an input. Without M4 the six structures are assumed; with M4 only their
  `k`-dependence is. Parity-odd structures do not exist for this case in four dimensions (no
  `ε` term is linear in a symmetric `h` with one `k`); M4 would confirm it.
* Linear equations only. The `einstein-equation-from-action` box (Lovelock, plan `lean/drafts/plans/einstein.md`) still
  assumes "at most two derivatives of the metric" for the full nonlinear equation. This plan makes
  that the leading term at weak field only; the nonlinear higher-curvature terms (`R²`, `Rμν Rμν`
  in the full equation, and the cubic `R³/m²` of Burgess eq. (3.1), which does not enter the linear
  equation) stay out. The box text must not claim more.
* The size of the coefficients is not derived. All bounds carry `Cb`; experiment bounds the
  curvature-squared ones only by `10^74` (Donoghue 1994) and the higher ones not at all.
* Two scales. The series bound holds only below the heavy scale `m`. For gravity with the electron
  integrated out that is the electron mass, far below LHC energies; above it the bound needs the
  theory with the electron kept. `lhc_exchange_correction` takes the heavy scale as a hypothesis.
* The photon's scale is the electron mass, not the Planck energy (Burgess 2004 Section 3.2.1).
  Writing the photon bound with `E_P` would be false; M3 keeps a general length.
* `Local` excludes the non-analytic loop terms. They are covered by M1, M2 and `low_energy_limit`
  but not by the explicit bounds.
* Dependencies not yet installed: `Reciprocity`/`FixedExchange` (scratch) and `DerivativeExpansion`
  (untracked; M3 no longer imports it, the map only lists it). Order of work: install the
  polarization result first (with `Reciprocal` defined through `ReciprocalOp`) or carry its four
  helper lemmas in M2; never two copies, and never two Props for the action input.
* The exact `FixesExchange` of the connect job is too strong at higher order
  (`exact_fixes_exchange_forbids_r_squared`). If it is installed as drafted, its docstring should
  say that it holds inside the two-derivative family; the all-orders input is `ReciprocalOp` or
  `FixesExchangeBelow`.
* Compile cost: `symEq` has six structures over 16 entries, and `waveAt s` has symbolic entries;
  keep each `simp only`/`ring` per entry as in `Forces.candidate_pureGauge`, split the divergence
  and gauge lemmas, and compile once per milestone with `leanc.sh --olean`.
* Signs: `contract`, `contract2`, `tr` carry the `sgn` factors; `candidate 1 (-1) 1 (-1) 1` is
  `2 • einstein` (`Forces.einstein_eq_candidate`). The numeric checks used the same conventions.

## 6. Map and TODO changes when done

Map (`map/data-2.js`, merge by id):

* `given-two-derivative-gravity` stays `k: 'as'` but shrinks. New `l: 'Field equations|are|covariant'`,
  `t: 'Field equations are covariant'`, `src: ["weinberg1979", "donoghue1994", "burgess2004"]`,
  `math`: for one wave the equation is a sum of the covariant structures, with a function of `k²`
  in front of each. `x`: any number of derivatives is allowed, and nonlocal terms too; what is
  assumed is covariance; for the explicit bounds also that the coefficients are a derivative series
  of two-scale size. `lean: ['AllOrders:Covariant', 'AllOrders:Covariant1', 'AllOrders:SimplePole',
  'AllOrders:Local', 'AllOrders:PlanckSized']`. The action input `ReciprocalOp` goes in
  `given-spin-two-reciprocity` if the connect job adds that box (with `Reciprocity:Reciprocal` defined through
  it); otherwise it is listed here. Only one of the two names is listed as the input.
* New box `two-derivatives`, `k: 'pr'`, Step 9, `l: 'At low energy|two derivatives|dominate'`,
  `src: ["donoghue1994#Section 3", "burgess2004#Sections 3.2 and 4.1.2", "nieuwenhuizen1973"]`,
  `d: ['given-two-derivative-gravity', 'given-spin-two-reciprocity']` (or without `given-spin-two-reciprocity`). No arrow to `collider-gravity-bound`:
  `collider-gravity-bound` is downstream of `einstein-equation-from-action`, so that arrow would close a cycle; `Scales` lemmas are only
  listed. `x`: spin 1: every conserved covariant equation is Maxwell's times a function of `k²`;
  spin 2: Einstein's times a function plus the R² term; the R² term changes the force between two
  sources by `Cb (E/E_P)²` below the heavy scale, with no massless pole, and at first order by a
  contact term; for light the scale is the electron mass. `g`: covariance, the action, a simple
  pole, the derivative series and the size `Cb` are inputs; the size is not tested; the full
  nonlinear equation is not covered. `lean`: `maxwell_all_orders`, `einstein_all_orders`,
  `einstein_all_orders_of_reciprocal`, `reciprocal_symEq_iff`, `scalarMode_passes`,
  `scalarMode_not_two_derivative`, `exchange_all_orders`, `photon_exchange_all_orders`,
  `fixes_exchange_below_of_no_pole`, `exists_fixes_exchange_below`, `low_energy_limit`,
  `coefficient_error`, `graviton_exchange_low_energy`, `correction_no_massless_pole`,
  `correction_first_order`, `planck_suppression`, `lhc_exchange_correction`, `planck_example`,
  `graviton_exchange_witness`, `DerivativeExpansion:error_bound`, `Scales:suppression_identity`.
* `flat-spacetime-maxwell`: `d: ['charge', 'two-derivatives', 'given-particle-content']`; add to `x` one sentence that at any
  number of derivatives a conserved covariant equation is Maxwell's times a function of `k²`.
* `linearized-einstein-equation`: `d: ['equivalence', 'two-derivatives', 'given-spin-two-reciprocity']` (the
  `polarization-shift` arrow removed per the connect job); keep the two-derivative uniqueness
  theorems, add `AllOrders:einstein_all_orders` and `AllOrders:exchange_all_orders` to `lean`.
* `sources.js`: add `nieuwenhuizen1973` (Nucl. Phys. B 60, 478, 1973,
  https://doi.org/10.1016/0550-3213(73)90194-6).
* Run `map/tools/leanindex.py` and `map/tools/check.js` after installing the modules.

TODO (`TODO.md`):

* Delete priority item 4 and the `given-two-derivative-gravity` item under "Forces and geometry".
* In "Two connections", replace "name the input `FixesExchange` ... in `given-two-derivative-gravity`" by
  the outcome: the input is `ReciprocalOp` (or `FixesExchangeBelow`), because the exact
  `FixesExchange` forbids the R² term (`exact_fixes_exchange_forbids_r_squared`).
* Add, under "Forces and geometry": "`given-two-derivative-gravity` now assumes covariance only (plus a
  two-scale derivative series for the explicit bounds). Optional: prove the six structures from
  rotations at one wave vector (plan M4). Open: the higher-curvature terms of the full nonlinear
  equation, which the `einstein-equation-from-action` plan still truncates at two derivatives; bounds above the
  electron mass, where the series in `E/m` fails."
* List this plan as `lean/drafts/plans/two-derivatives.md` with the other written plans.

## Skeptic points adopted (for the record)

All thirteen points were checked and adopted: two scales in `PlanckSized` (sources re-read in the
review; the linear-equation power counting gives `ℓP² ℓm^{2(n-1)}`); `correction_is_contact`
renamed `correction_no_massless_pole` plus `correction_first_order`; headline theorems take
`Covariant K`; arbitrary coefficient functions instead of polynomials, with `waveAt s` covering
`s > 0`, `s < 0` and `s = 0` in one formula (test-field ranks checked); one Prop for the action
input; per-wave `reciprocal_symEq_iff` for every `k ≠ 0` (witnesses `η` and `Ksgn`, bracket
`4E² - s²`, checked); `A ≠ 0` added to `fixes_exchange_below_of_no_pole` (kernel field
`tH22 - η/3`, checked) and `exists_fixes_exchange_below`; timelike wave for `s < 0` (checked);
`coefficient_error` proved directly with no division; normalization of `Cb`; the witnesses
rewritten; the photon exchange sign; Uehling-type instead of Euler-Heisenberg.

## Skeptic points not adopted

None. Two small refinements of the suggested fixes: (1) the skeptic proposed separate wave vectors
for `s > 0`, `s < 0` and `s = 0`; the plan uses the single family `waveAt s`, which covers all three
with no square root. (2) The skeptic's LHC figure `2.6e-30 · Cb` assumes `qm = 0`; with the stated
hypothesis `ℓm² |s| ≤ 1/2` the plan gets `x < 2.6e-30 · Cb` and an exchange error below
`5.2e-30 · Cb · (|N| + |D|)`, which is the precise form.
