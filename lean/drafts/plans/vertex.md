# Plan: replace `given-external-leg-factorization` with a specified interaction and a theorem

Key: vertex. Status: plan revised. M1 is `lean/drafts/vertex/Born.lean`. This session does not edit `map/`, `TODO.md`, or `lean/FromAxioms/`.

## 1. What the box carries now

`given-external-leg-factorization` (map/data-2.js, id `given-external-leg-factorization`, k `as`, no `lean`, no `g`) assumes six things at once:

1. the vertex of a spinless line with a spin-1 carrier, `e (p+p')·ε`;
2. the spin-½ vertex `e γ·ε` and the spin-2 vertex `g[ε(p,p')+ε(p',p)]`;
3. the propagator `1/(p²+m²)`, with Dirac's numerator for spin ½;
4. a carrier with `q² = 0` and `q·ε = 0`;
5. which diagrams to add at lowest order: the two orderings for Compton, and one-photon exchange for two charges at rest;
6. that this exchange, with its sign, is the energy between the charges.

It has three direct users:

* `soft-emission-factor` uses it as a premise (formal.js `"given-external-leg-factorization>soft-emission-factor": premise`).
* `quantum-electrodynamics` and `one-photon-coulomb-law` use it as context (`given-external-leg-factorization~`).

Through `soft-emission-factor` the 29 checked results rest on it. They include charge, no-spin-three, equivalence, symmetry-group, maxwell, weak-einstein, gauge-principle, lorentz-force, push-pull, curvature-side boxes, planck, bekenstein, area-capacity and H. Descendants of `soft-emission-factor` from `d` in map/data-*.js: 43 boxes, 29 of kind `pr`.

The Lean that consumes these rules takes "vertex over propagator" as a formula written into the statement. It never derives it:

* `Soft.scalar_soft_factor_outgoing`, `Soft.scalar_soft_factor_incoming`, `Soft.soft1_from_poles`: the numerator is `e * B (p + (p+q)) ε` and the denominator is `B (p+q)(p+q) + m²`.
* `Soft.fermion_soft_numerator`, `Soft.fermion_soft_factor_outgoing`, `Soft.fermion_soft_factor_scaling`: the Dirac numerator `(slash γ (p+q) + w)`.
* `Soft.graviton_soft_factor_outgoing` and `Soft.graviton_soft_factor_traceless`.
* `Links.spinPoleTerm`, a def: `2 g (e·(p+p')/2)^j / ((p+sq)² + m²)`. `Links.spinPoleTerm_eq` and `Links.spin_soft_factor_from_poles` (= `HigherSpin.soft`) build on it, and so do `Links.no_long_range_force_from_poles`, `Links.gravitonPoleSum` / `gravitonPoleSum_eq` (= `Forces.soft2`) and `Links.soft_factor_of_particle_in_its_rest_frame`.
* `QEDScattering.electron`, `QEDScattering.diagrams` / `compton` (two covariant orderings put in by definition) and `QEDScattering.exchange`. The minus sign in `exchange` is put in by definition; its sign is checked against the field energy by `static_exchange_field_energy`. `exchange_conserved` says `exchange = -kdot J' J / ksq k` when `kdot k J = 0`. `static_exchange` with `k 0 = 0` is `+q₁ q₂ / (k 1² + k 2² + k 3²)`.

Free-field material that is already checked and can be reused:

* QuantumField: `Fock` = `MvPolynomial M ℂ`, `fockRaise`, `fockLower`, `fock_commutator`, `fockLower_one`, `fockRaise_comm`, `fockLower_comm`, `fock_quanta`, `modeEnergy`, `level`, `level_eq`, `fock_energy_monomial`, `fock_levels`, `lattice_fock_model`.
* Fermions: `FermiSpace`, `fermiRaise`, `fermiLower`, `fermiModel_rules`.
* Sources: `sourced_hamiltonian`, `sourceEnergy`, `sourceEnergy_nonpos`.

None of these has an interaction cubic in the fields, and none has perturbation theory. `SpinStatistics.vectorSum` is the real spin-1 sum used for parity. It is not `Σ u ū` or `Σ v v̄`.

## 2. The decision: what replaces `given-external-leg-factorization`

Two changes replace it. Neither is installed in this session.

**First, a new checked box `tree-rules`, "Vertex and propagator from the interaction".** Start from a specified local Hamiltonian `H = H0 + V` on polynomial Fock space. Lean proves three things, for a spinless line:

* The order-`λg` term of `V + V G0(E) V`, taken between free states of equal energy, is exactly the sum over lines of vertex over propagator. That is `-λ Σ_n Links.spinPoleTerm j (s n) (g n) (m n) (p n) q e`, and so it equals `-λ HigherSpin.soft j …`, for a radiation-gauge polarization.
* The propagator `1/(p²+m²)` comes out of the sum of the two time orderings.
* The vertex `2g(e·p)^j` comes out of a local coupling, chosen so that its on-shell matrix element reproduces Weinberg's 1964 vertex, through the Fourier sum over a periodic grid.

`resolvent_series` is not one of these claims. It needs a complete norm and `‖V G0‖ < 1`, and polynomial Fock space is not given that norm here.

**Second, a smaller assumed box `given-interaction`, "A specified interaction, read at lowest order".** It keeps only what cannot be proved in a finite model:

* (a) The interaction is the stated local coupling. The collision is a contact product `λ Σ_x Π_n φ_n(x)` of distinct charged species. The carrier of spin `j` couples by `j` spatial derivatives of each charged field, with its own strength `g_n`. The coupling is chosen so that the on-shell matrix element reproduces the vertex Weinberg (1964) derived from Lorentz invariance. It is not derived here from a local derivative coupling, and it is not "the coupling the covariant derivative adds": that reading would use `local-phase-invariance`, which is a descendant of `soft-emission-factor`. Gauge invariance is not assumed. The charges `g_n` are free, and charge conservation is still derived downstream.
* (b) The amplitude that experiment measures is the lowest-order T-matrix element `⟨f|V|ψ⁺⟩` between free states with equal energy. This is the S-matrix reading of Lippmann-Schwinger and of Weinberg 1995 §3.5: asymptotic states are free, and `iε` is set aside because the pole denominators are kept nonzero. The second-order Dyson coefficient is not this element (see M1b).
* (c) The carrier's polarization is spatial and across its momentum, in the given frame (radiation gauge). In Lean this is the Prop `RadiationGauge q e`, with a witness. Item 4 of §1, `q·ε = 0`, stays here. It does not become a theorem. Downstream proofs evaluate `HigherSpin.soft` and `Forces.soft1` at `e + c q`, where the time component need not vanish. That extension is not derived (see M5).

So the 29 results would rest on `given-interaction`, a strictly smaller assumption, through `tree-rules`. Items 3 and 5 of §1, and the scalar parts of items 1 and 2, become theorems. Item 4 does not.

* The spin-½ vertex is M7, not started here. Until it lands, the fermion lemmas in `soft-emission-factor` and `quantum-electrodynamics` keep `given-interaction~` as context, plus `given-free-field-modes~` for the spinor sums.
* The Coulomb sign (item 6) is the corrected identity in M6. M6 does not by itself make the exchange the energy: the Coulomb-gauge Hamiltonian is a further input of `one-photon-coulomb-law`, not of (a).

### How this proof differs from the literature

The textbook route goes: Dyson series, then Wick's theorem, then Feynman propagators with `iε`, then a Fourier transform (Peskin-Schroeder, 2018 CRC reissue, §§4.2-4.4; Weinberg chapter 6). The route here starts from Weinberg §3.5, old-fashioned perturbation theory, which is the resolvent / Born series. With the radiation-gauge vertex and on-shell external energies, the two time orderings of each internal line add to the covariant propagator. The scalar identity is exact:

* `(2ω)⁻¹ [1/(P0−ω) + 1/(−P0−ω)] = 1/(P0²−ω²) = −1/(P·P+m²)`, hence the factor `-λ` in front of `Links.spinPoleTerm`.

For spin ½ the same partial-fraction identity, with the minus sign on the antiparticle ordering, cancels the `γ⁰` pieces. That minus sign is the fermion ordering. M3 does not derive it, and it does not tie back to `free-spin-statistics`. The spin sums `Σ u ū` and `Σ v v̄` are not in the library. M7a has to fix the convention `Σ v v̄ = −N(−ω)` before the sign means the antiparticle numerator.

What this buys, inside that scope:

* no `iε`, no limits and no distributions on the pole identity itself;
* Lorentz covariance of the scalar denominator is an identity, not an assumption;
* for a contact hard vertex the identity is exact at every carrier momentum, not only soft ones.

M1b and M2 are a second route. They are not on the critical path. M1b does not identify the second-order Dyson coefficient with the T-matrix element.

## 3. Published sources (all verified)

DOIs were checked against Crossref for title, authors and year.

* Dyson, "The Radiation Theories of Tomonaga, Schwinger, and Feynman", Phys. Rev. 75, 486 (1949). doi:10.1103/PhysRev.75.486. Dyson series. New key `dyson1949`.
* Wick, "The Evaluation of the Collision Matrix", Phys. Rev. 80, 268 (1950). doi:10.1103/PhysRev.80.268. Wick's theorem. New key `wick1950`.
* Lippmann and Schwinger, "Variational Principles for Scattering Processes. I", Phys. Rev. 79, 469 (1950). doi:10.1103/PhysRev.79.469. The T-matrix and Born series. New key `lippmann1950`.
* Isserlis, "On a formula for the product-moment coefficient of any order of a normal frequency distribution in any number of variables", Biometrika 12, 134 (1918). doi:10.1093/biomet/12.1-2.134. Cite only if M2 says so. Optional key `isserlis1918`.
* Feynman, "Space-Time Approach to Quantum Electrodynamics", Phys. Rev. 76, 769 (1949). doi:10.1103/PhysRev.76.769. Existing key `feynman1949`.
* Weinberg, "Photons and Gravitons in S-Matrix Theory…", Phys. Rev. 135, B1049 (1964). doi:10.1103/PhysRev.135.B1049. The on-shell emission vertex `∝ (p·ε)^j` from Lorentz invariance, and the soft factors. Existing key `weinberg1964`. Not a derivation from a local derivative coupling.
* Weinberg, *The Quantum Theory of Fields I* (CUP 1995). doi:10.1017/CBO9781139644167. Existing key `weinberg1995`. Cite:
  * §3.5: old-fashioned perturbation theory.
  * ch. 6, "The Feynman Rules", at chapter level.
  * ch. 8, "Electrodynamics", at chapter level: Coulomb gauge, and the Coulomb term cancelling the non-covariant part of the propagator.
  * §13.1: soft photons, already cited by the map.
  * Section numbers inside ch. 6 and ch. 8 were not confirmed online. Do not cite an unverified remark that old-fashioned perturbation theory hides covariance.
* Peskin and Schroeder, *An Introduction to Quantum Field Theory*. The DOI 10.1201/9780429503559 on the existing key `peskin1995` is the 2018 CRC reissue (Crossref year 2018), not the 1995 printing. Cite §§4.2-4.4 against that reissue. The section titles are "Perturbation expansion of correlation functions", "Wick's theorem" and "Feynman diagrams".

## 4. Named hypotheses (Prop defs), with witnesses

| Name (Lean) | Content | Source | Witness |
|---|---|---|---|
| `TreeVertex.RadiationGauge (q : Fin 4 → ℝ) (e : Fin 4 → ℂ) : Prop` | `e 0 = 0 ∧ q 1 * e 1 + q 2 * e 2 + q 3 * e 3 = 0`. This implies `HigherSpin.mink (Links.complexVec q) e = 0`. | Weinberg 1995 ch. 8; weinberg1964 | Real null `qRad := ![1, 0, 0, 1]` (not `HigherSpin.qUp`, which is `Fin 4 → ℂ`) and `HigherSpin.pol` = `(0, 1, I, 0)`. `Links.complexVec qRad = HigherSpin.qUp`. |
| `TreeVertex.NoUmklapp (π : G → Fin 3 → ℝ) (k q : G) : Prop` | `π (k + q) = π k + π q ∧ π (-(k + q)) = -(π k + π q)`. Both the line and the negated line. | model condition | `N = 8`, `π k = (2 * Real.pi / N) * (ZMod.valMinAbs k : ℝ)`, representatives in `(-N/2, N/2]`. For `k = q = 1`, `valMinAbs` keeps `1+1` and `-(1+1)` unwrapped. |
| (words only, box `given-interaction`) | the measured amplitude is `⟨f\|V\|ψ⁺⟩` at equal energy, not the raw second-order Dyson coefficient | lippmann1950; weinberg1995 §3.5 | n/a, a reading |
| (words only, input of `one-photon-coulomb-law`, not of `tree-rules`) | the static interaction is the Coulomb-gauge Hamiltonian `H_C`: `½ ρ G ρ` from Gauss's law, plus the transverse coupling | weinberg1995 ch. 8 | n/a, a reading. Not item (a). |

Energy conservation `E_i = E_f` and nonzero pole denominators (`Forces.minkowski (p n) q ≠ 0`) are kinematic hypotheses, not new Props. The same is done now in `QEDScattering.compton_ward`.

The M5 witness that meets `E_i = E_f` with the square-root dispersion: put the incoming particle at rest and set its mass to `ω_b (π q) + ‖π q‖`. Outgoing energy is then `ω_b + ‖π q‖`. With `N = 8`, `‖π q‖ = 2 * Real.pi / 8` when `valMinAbs q = 1`, not `1`. The carrier momentum in the witness is `(|π q|, π q)`, not `HigherSpin.qUp`. `HigherSpin.pol` is still transverse to that ray.

## 5. Milestones

Each milestone is one Lean file under `lean/drafts/vertex/`, not under `lean/FromAxioms/`. Installing into `FromAxioms` is later, and not this session. The critical path for `soft-emission-factor` is M1, M3, M4a, M4b, M5. M4b proves matrix elements with `MvPolynomial.coeff`, so M2 is not on the critical path. M1b and M2 are the optional Dyson/Wick route. M6 and M7 are not started here. M7 is blocked on M7a.

### M1 `Born.lean`: the resolvent series in a ring and in finite dimensions (3 h)

Proved in `lean/drafts/vertex/Born.lean`. Scope: a ring, and a complete normed ring (square matrices with the Frobenius norm are the finite-dimensional case). `QuantumField.Fock` = `MvPolynomial M ℂ` is not given a complete norm in this file, and creation operators are not bounded here, so `resolvent_series` is not applied to it and is not a `tree-rules` claim.

Reuse from Mathlib: `spectrum.resolvent_sub_resolvent`, `Ring.inverse_sub_inverse`, `NormedRing.inverse_one_sub_nth_order'`, `geom_series_eq_inverse`, `Matrix.mul_apply`, `Matrix.diagonal`.

```lean
namespace FromAxioms.Born
theorem lippmann_schwinger {G0 G H0 V z : A} (h0 : G0 * (z - H0) = 1)
    (h : (z - (H0 + V)) * G = 1) : G = G0 + G0 * V * G
/-- From `Ring.inverse_sub_inverse`: full resolvent on the left. -/
theorem lippmann_schwinger_left (h0 : IsUnit (z - H0)) (hV : IsUnit (z - (H0 + V))) :
    Ring.inverse (z - (H0 + V)) - Ring.inverse (z - H0)
      = Ring.inverse (z - (H0 + V)) * V * Ring.inverse (z - H0)
/-- From `spectrum.resolvent_sub_resolvent`, right-handed form. -/
theorem lippmann_schwinger_resolvent {H0 V : A} {z : ℂ}
    (h0 : z ∈ resolventSet ℂ H0) (hV : z ∈ resolventSet ℂ (H0 + V)) :
    resolvent (H0 + V) z = resolvent H0 z + resolvent H0 z * V * resolvent (H0 + V) z
theorem born_finite (h : G = G0 + G0 * V * G) (n : ℕ) :
    G = (∑ k ∈ Finset.range n, (G0 * V) ^ k * G0) + (G0 * V) ^ n * G
theorem born_two (h : G = G0 + G0 * V * G) :
    G = G0 + G0 * V * G0 + G0 * V * G0 * V * G
/-- Needs `‖V * G0‖ < 1` in a complete normed ring. Not for Fock. -/
theorem resolvent_series (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1) :
    Ring.inverse (Ring.inverse G0 - V) = ∑' n, G0 * (V * G0) ^ n
theorem resolvent_truncation (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1) (n : ℕ) :
    Ring.inverse (Ring.inverse G0 - V)
      = (∑ k ∈ Finset.range n, G0 * (V * G0) ^ k)
        + G0 * (V * G0) ^ n * Ring.inverse (1 - V * G0)
theorem resolvent_series_matrix (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1) :
    -- Frobenius norm on `Matrix (Fin n) (Fin n) ℂ`, which is complete
theorem second_order_element (E : ι → ℂ) (V : Matrix ι ι ℂ) (z : ℂ) (f i : ι) :
    (V * Matrix.diagonal (fun n => (z - E n)⁻¹) * V) f i
      = ∑ n, V f n * V n i / (z - E n)
/-- `F 1 1 - F 1 0 - F 0 1 + F 0 0`, the coefficient of `λ g` in a quadratic. -/
def lambdaGCoeff (F : ℂ → ℂ → ℂ) : ℂ
/-- Cross term of `V = Vh + Ve`: the order-`λg` piece once each factor carries one coupling. -/
theorem lambda_g_cross (G Vh Ve : A) (bracket : A →ₗ[ℂ] ℂ) :
    bracket ((Vh + Ve) * G * (Vh + Ve))
      - bracket (Vh * G * Vh) - bracket (Ve * G * Ve)
      = bracket (Vh * G * Ve) + bracket (Ve * G * Vh)
/-- Same cross term, read as the `λ g` coefficient of `⟨V + V G V⟩` with `V = λ Vh + g Ve`. -/
theorem lambda_g_coeff (G Vh Ve : A) (bracket : A →ₗ[ℂ] ℂ) :
    lambdaGCoeff (fun lam g => bracket (lam • Vh + g • Ve
        + (lam • Vh + g • Ve) * G * (lam • Vh + g • Ve)))
      = bracket (Vh * G * Ve + Ve * G * Vh)
```

Witnesses, all satisfiable: `lippmann_schwinger_hypotheses_hold` on `ℂ` with `V ≠ 0`; `born_two_matrix_witness` on `Matrix (Fin 2) (Fin 2) ℂ` with nilpotent `!![0, 1; 0, 0]` and a nonzero `G0 * V * G0`; `resolvent_series_hypotheses_hold` on `ℂ`; `resolvent_series_matrix_hypotheses_hold` with `‖V‖ < 1` and `V ≠ 0` in the Frobenius norm; `second_order_element_ne_zero`; `lambda_g_coeff_ne_zero`; `lippmann_schwinger_resolvent_hypotheses_hold`.

No `freeResolvent` on `Fock`. The bilinearity lemma is this algebra, not a Fock definition. M5 cites `lambda_g_coeff` when the bracket is a matrix element.

### M1b `Dyson.lean`: the first-order amplitude, not a direct equality (4 h, off the critical path)

`switched_pair` is right, and on shell (`a + b = 0`) it is `(1 / (I * b + η)) * (1 / (2 * η))`. The half-range second-order Dyson coefficient therefore carries `1/(2η)`, and the first-order term carries `1/η`. Neither is `V_fn V_ni / (E_i - E_n + I * η)`. Do not claim that equality.

Tie Dyson to the resolvent through the first-order state amplitude. `integral_exp_mul_complex_Iic` gives `∫_{t ≤ 0} exp(a t) dt = 1 / a` when `0 < a.re`. With `a = I * (E_n - E_i) + η` and `0 < η`,

```lean
theorem switched_pair (a b η : ℝ) (hη : 0 < η) :
    ∫ t₁ in Set.Iic (0 : ℝ), ∫ t₂ in Set.Iic t₁,
        cexp ((I * a + η) * t₁) * cexp ((I * b + η) * t₂)
      = 1 / (I * b + η) * (1 / (I * (a + b) + 2 * η))
theorem dyson_first_order (En Ei η : ℝ) (hη : 0 < η) (Vni : ℂ) :
    (-I) * (∫ t in Set.Iic (0 : ℝ), cexp ((I * (En - Ei) + η) * t)) * Vni
      = Vni / (Ei - En + I * η)
/-- `T_fi = ⟨f|V|ψ⁺⟩`, with `ψ⁺` the Lippmann-Schwinger state, expanded to second order.
The second-order Dyson coefficient is not this number. -/
def tElementToSecond (VfV VfG0V : ℂ) : ℂ := VfV + VfG0V
```

On shell, `tElementToSecond` uses `dyson_first_order` inside `ψ⁺`, then one more `V`. It is not `(-I)^2` times `switched_pair`.

### M2 `Wick.lean`: Wick's theorem on polynomial Fock space (5 h, off the critical path)

Unchanged as an optional second derivation. Not used by M4. `tree-rules` does not list it unless this file is finished and installed.

The statements `lin`, `vev`, `contraction`, `wick`, `vev_prod_eq_wick`, `wick_odd`, `fieldAt`, `interaction_picture` and `feynman_contraction` stay as previously sketched. Proof by induction with `QuantumField.fock_commutator`. Witness: four fields in two modes, three pairings, two of them nonzero.

### M3 `Orderings.lean`: two time orderings add to the covariant propagator (2 h, pure algebra)

```lean
theorem two_orderings (P0 ω : ℝ) (hω : ω ≠ 0) (h₁ : P0 - ω ≠ 0) (h₂ : P0 + ω ≠ 0) :
    (2 * ω)⁻¹ * (1 / (P0 - ω) + 1 / (-P0 - ω)) = 1 / (P0 ^ 2 - ω ^ 2)
theorem covariant_denominator (P : Fin 4 → ℝ) (m ω : ℝ)
    (hω : ω ^ 2 = P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2 + m ^ 2) :
    P 0 ^ 2 - ω ^ 2 = -(Forces.minkowski P P + m ^ 2)
/-- Same partial-fraction identity as `two_orderings`: Lagrange interpolation of a numerator
linear in `P0`. The minus sign on the second ordering is an input, not a theorem. -/
theorem two_orderings_spinor {R} [Ring R] [Algebra ℝ R] (γ0 K : R) (P0 ω : ℝ) … :
    (2 * ω)⁻¹ • ((P0 - ω)⁻¹ • (ω • γ0 + K) - (P0 + ω)⁻¹ • ((-ω) • γ0 + K))
      = (P0 ^ 2 - ω ^ 2)⁻¹ • (P0 • γ0 + K)
/-- The boson sign does not leave a contact term. The difference from the covariant numerator
is the non-covariant pole `(K / ω - γ0) / (P0 + ω)`, which still depends on `K`. -/
theorem wrong_sign_not_covariant {R} [Ring R] [Algebra ℝ R] (γ0 K : R) (P0 ω : ℝ)
    (hω : ω ≠ 0) (h₁ : P0 - ω ≠ 0) (h₂ : P0 + ω ≠ 0) :
    (2 * ω)⁻¹ • ((P0 - ω)⁻¹ • (ω • γ0 + K) + (P0 + ω)⁻¹ • ((-ω) • γ0 + K))
      - (P0 ^ 2 - ω ^ 2)⁻¹ • (P0 • γ0 + K)
      = (P0 + ω)⁻¹ • ((ω⁻¹ : ℝ) • K - γ0)
```

`two_orderings_spinor` is not a derivation of the fermion sign, and M3 does not mention `free-spin-statistics`. The identification with `QEDScattering.electron` waits until M7a has fixed `Σ v v̄ = -N(-ω)`. Reuses `Forces.minkowski_apply`. Witness: `P0 = 2`, `ω = 1`.

### M4a `Grid.lean`: the periodic grid and the fields (part of 10-15 h)

* Grid `G := ZMod N × ZMod N × ZMod N`. Plane waves `ψ k x := ZMod.stdAddChar (k ⬝ x)`.
* `π k` uses `ZMod.valMinAbs`, not the representative in `[0, N)`. Then `π (-K) = -π K` holds as integers, not only mod N.
* `NoUmklapp` is the two-sided statement in §4, including the negated line.
* Modes: `inductive Mode (ι) | part (n : ι) (k : G) | anti (n : ι) (k : G) | carrier (k : G)`. Fock space `QuantumField.Fock (Mode ι)`.
* `ω (part n k) = ω (anti n k) = Real.sqrt (‖π k‖² + (m n)²)`, and `ω (carrier k) = ‖π k‖`. This is not `QuantumField.ringK`.
* Spectral derivative `D v ψ_k = I * (v ⬝ π k) • ψ_k`.
* Fields `φ n x` and the carrier field, as double sums.

```lean
theorem plane_wave_sum (a b c : G) : ∑ x, ψ a x * ψ b x * conj (ψ c x)
    = if a + b = c then (Fintype.card G : ℂ) else 0
```

Mathlib: `AddChar.sum_eq_ite`, `ZMod.isPrimitive_stdAddChar`.

### M4b `TreeVertex.lean`: one matrix element for every vertex (rest of the 10-15 h)

M4 does not call M2. Matrix elements are `MvPolynomial.coeff` of a product of linear fields (`fockRaise`, `fockLower`, `MvPolynomial.pderiv_monomial`). One lemma covers all four line shapes, so the old list is not missing a case:

* emission, outgoing line;
* pair creation;
* annihilation, the incoming line with `s = -1`: `⟨carrier q ← part n p, anti n (q - p)⟩`;
* the crossed hard element, where `Vh` removes an antiparticle instead of creating particle `n`.

`Vh` is Hermitian: it includes `+` the conjugate term. For distinct species that conjugate does not contribute at order `λg`. Prove that as `hard_conjugate_vanishes`.

```lean
theorem linear_field_matrix … : MvPolynomial.coeff f (product of linears on monomial i) = …
theorem hard_conjugate_vanishes … : the h.c. summand has coefficient 0 at order λ g
theorem mode_is_one_orbit {m : ℝ} (hm : 0 < m) (v : Fin 3 → ℝ) :
    ∃ Λ : Wigner.timeKeeping, Λ • Wigner.rest hm = Wigner.shellPoint hm v
```

`linear_field_matrix` uses `QuantumField.fock_commutator`. That is the proof path `fock-creation-annihilation>tree-rules`. `mode_is_one_orbit` is `Wigner.shell_is_one_orbit`. That is the proof path `massive-particle-representation>tree-rules`.

`spatialDot e (π k) = HigherSpin.mink e (Links.complexVec p)` when `e 0 = 0`. That is the numerator of `Links.spinPoleTerm` only together with `RadiationGauge`, which stays a hypothesis.

Witness: `N = 8`, one in-line and one out-line species, `valMinAbs` momenta small enough for `NoUmklapp`, and `emission` coefficient nonzero.

### M5 `SoftFromInteraction.lean`: the order-λg element is the soft sum (8-12 h)

Raised from 6 h. Most of the time is showing that every other monomial of `Vh` and `Ve` has coefficient zero. The amplitude is only for radiation-gauge `e`. It is not claimed at `e + c q`.

```lean
theorem radiation_gauge_decomp (q : Fin 4 → ℝ) (e : Fin 4 → ℂ)
    (hq0 : q 0 ≠ 0) (hnull : Forces.minkowski q q = 0)
    (he : HigherSpin.mink (Links.complexVec q) e = 0) :
    ∃ eRad : Fin 4 → ℂ, ∃ c : ℂ,
      TreeVertex.RadiationGauge q eRad ∧ e = eRad + c • Links.complexVec q
/-- `λg` coefficient, from `Born.lambda_g_coeff`, not by defining `emissionAmp` to be it. -/
theorem emission_cross (hE : E_i = E_f) (hR : RadiationGauge q e) (hU : NoUmklapp …) … :
    lambdaGCoeff … = extNorm … * (-λ) * ∑ n, Links.spinPoleTerm j (s n) (g n) (m n) (p n) q e
theorem soft_from_interaction … :
    … = extNorm … * (-λ) * HigherSpin.soft j … (Links.complexVec q) e
theorem emission_amplitude_ne_zero :
    -- N = 8, q physical = (|π q|, π q) with |π q| = 2π/8, e = HigherSpin.pol,
    -- in-particle at rest, mass = ω_b(π q) + |π q|, so E_i = E_f
```

`radiation_gauge_decomp` is the lemma that splits a transverse polarization. Using it to move off radiation gauge needs `∑ s g = 0` for spin 1, which is charge conservation, a descendant of `soft-emission-factor`. That step is not taken. For `j = 1`, `soft(e) = soft(e_rad) + c * ∑ s g` is not a theorem of this file.

Later text of `soft-emission-factor`, at install: the box is derived for radiation-gauge polarizations. Values at `e + c q` are the same formula in another frame, which is the reading `polarization-shift` already assumes. Do not say `q·ε = 0` was proved.

Reuses M3 `two_orderings` and `covariant_denominator`, M4b, `Links.spinPoleTerm_eq`, `Links.spin_soft_factor_from_poles`. The result is exact for every `q` allowed by `NoUmklapp` and the pole hypotheses. The soft limit is not required.

### M6 `CoulombGauge.lean`: the Coulomb identity and its sign (4 h; not started)

Does not by itself finish `one-photon-coulomb-law`, and does not discharge audit B9-2. `given-interaction` (a) is not the Coulomb-gauge Hamiltonian. Gauss's law puts `½ ρ G ρ` into `H_C`; that Hamiltonian is an input of `one-photon-coulomb-law`. Weinberg chapter 8 is the citation, at chapter level: the Coulomb term cancels the non-covariant part of the propagator. What is left of the audit, once `H_C` is named, is "the first-order energy shift is `⟨H_C⟩`" plus "transverse exchange vanishes for a current with `J⃗ = 0`".

`gauss_constraint_energy` is classical and close to the existing `static_exchange_field_energy`. It does not replace that input.

The transverse identity, mostly-plus metric, both currents conserved. The old sign (transverse term plus `J'0 J0 / |k⃗|²` equal to `-exchange`) is false. The static check is part of the statement, not a note to fix later.

```lean
def transverse (k : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0)
    - k i.succ * k j.succ / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)
theorem coulomb_plus_transverse (ξ : ℝ) (k J J' : Fin 4 → ℝ)
    (hc : Forces.kdot k J = 0) (hc' : Forces.kdot k J' = 0)
    (hk : Forces.ksq k ≠ 0) (hs : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0) :
    J' 0 * J 0 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)
      - (∑ i, ∑ j, J' i.succ * transverse k i j * J j.succ) / Forces.ksq k
      = QEDScattering.exchange ξ k J J'
```

Check, and a lemma: if `k 0 = 0` and `J = ![q₁, 0, 0, 0]`, `J' = ![q₂, 0, 0, 0]`, the left side is `q₁ * q₂ / |k⃗|²`, which is `QEDScattering.static_exchange`. The transverse sum is zero. This uses `exchange_conserved`: `exchange = -Forces.kdot J' J / Forces.ksq k`.

At install, `one-photon-coulomb-law` names `H_C` in its text. Prefer a context reading from `flat-spacetime-maxwell` (Gauss's law is already upstream of `one-photon-coulomb-law`, so no cycle) over putting `H_C` into item (a). Do not add `H_C` to the premise of `tree-rules`.

The B9-1 sentence in TODO is a different request: add `electric-repulsion-gravitational-attraction` to `d`, or tie `QEDScattering.static_exchange` to `Links.coulomb_weight_from_maxwell_equation` and `Links.like_charges_repel_and_masses_attract`. M6 may cite those lemmas. It is not ticked in this session.

### M7a `SpinSums.lean`: Dirac projectors (about 6 h, not started)

`Σ u ū` and `Σ v v̄` are not in the library. Only the parity lemmas in `SpinStatistics` exist (`vectorSum_even` and the spin-½ exchange lemmas). This file has to define the sums and prove `Σ v v̄ = -N(-ω)` in the `Soft.g0` / `QEDScattering.electron` convention, or record that equality as a named hypothesis with a witness. M3's fermion sign means the antiparticle numerator only after this convention is fixed.

### M7 `DiracTree.lean`: the spin-½ line (about 12 h after M7a, 15-20 h if M7a is folded in; not started)

* Model on `QuantumField.FermiSpace`, interaction `V = e Σ_x ψ̄ γⁱ ψ A_i`, spinors from M7a.
* Compton at order `e²` equals `QEDScattering.compton`, using `two_orderings_spinor` and the M7a sign. Not using the false contact-term claim.
* Fermion soft factor equals `Soft.fermion_soft_factor_outgoing`.
* This is what would retire the remaining context uses. Not started in this session.

## 6. Risks

* **Fock bookkeeping (M4b/M5).** Matrix elements of cubic operators on `MvPolynomial (Mode ι) ℂ` are the cost. Distinct species and modes occupied at most once avoid Bose factors. M4b's one `linear_field_matrix` is the only coefficient lemma M5 should call.
* **Umklapp.** Labels add in `ZMod N`. `NoUmklapp` includes the negated line, and `π` uses `valMinAbs`. The witness stays inside `(-N/2, N/2]`.
* **Not `lattice_fock_model`.** Dispersion is `√(π²+m²)` with a spectral derivative, not `ringK`. The box must say so. Do not depend on `free-lattice-field`: there is no proof path. An optional Klein-Gordon tie is a separate later lemma, not an arrow, unless it is actually proved and listed.
* **Radiation gauge is frame-dependent.** The derived amplitude is `M·e` for spatial transverse `e`. `polarization-shift` keeps its own reading. The new box must not claim covariance of `e`, and must not claim the value at `e + c q`.
* **Scope.** Contact hard vertex only. Weinberg 1964 covers a general hard amplitude by pole dominance. The `g` line must say "for a contact collision".
* **Signs.** The overall `-λ` matches `two_orderings` plus `covariant_denominator`. Overall factors of `i` are stripped, as in `QEDScattering`. Fix the scalar `extNorm` once, in M5.
* **M1's series.** `‖V G0‖ < 1` is not a hypothesis one can drop. It is not a `tree-rules` input.
* **Wick recursion,** if M2 is done: `termination_by us.length`.
* **Map cycle.** `tree-rules` may depend on `fock-creation-annihilation` and `particle`. Ancestors of those, checked, contain no descendant of `soft-emission-factor`. It must not depend on `local-phase-invariance` or `flat-spacetime-maxwell`. It must not depend on `free-lattice-field`.

## 7. Later install (not this session)

Do not edit the map or TODO now. Do not tick any TODO item now. Line numbers in TODO go stale; the anchors below are the text.

`check.js` requires every arrow to go down (`from.r < to.r`) and, for an arrow between two checked boxes, a Lean proof path. `free-lattice-field>tree-rules` has none: M4 uses `Fock` and `fock_commutator`, not a `free-lattice-field` theorem, and the dispersion is not `ringK`. Drop `free-lattice-field` from `d`.

**Rows.** `fock-creation-annihilation` is row 13, `free-lattice-field` row 14, `soft-emission-factor` row 12. Dependencies must sit strictly above. Planned layout, then a geometry pass (`check.js`: boxes at least 8px apart, routes clear):

* Move `fock-creation-annihilation` from row 13 to row 12. Column `c 8.6` collides with `positive-energy-classification` at `c 8.5` on that row, so the column moves too. Row 12 is still below `exchange` (row 10) and `pauli-exclusion` (row 11).
* Put `given-interaction` where `given-external-leg-factorization` sits (row 11).
* Put `tree-rules` at row 13, below `fock-creation-annihilation`.
* Put `soft-emission-factor` at row 14.
* Increase the row of every descendant of `soft-emission-factor` by 2, and of no other box. An arrow into a descendant from a non-descendant stays downward. An arrow between two descendants keeps its gap. Non-descendants that share a destination row (`dirac-mass-shell`, `schrodinger-evolution`, `free-lattice-field`, `given-particle-content`, `given-two-derivative-gravity`, `range`, and the open boxes) are not shifted; the geometry pass has to separate columns.

**`map/data-2.js`, when that layout is done.**

* Replace `given-external-leg-factorization` with `given-interaction` (k `as`). `math` and `x` hold (a), (b) and (c) only. `src`: `["weinberg1964", "lippmann1950", "weinberg1995#Section 3.5"]`. `d: []`. Item (c) is where `q·ε = 0` goes. Do not say it was proved.
* Add `tree-rules` (k `pr`).
  * x: the contact interaction on Fock space; two time orders add to `1/(p²+m²)`; the local coupling reproduces the on-shell vertex `2g(e·p)^j` for a radiation-gauge `e`; the order-`λg` element is the sum of vertex over propagator. Not the norm-bounded series, and not `e + c q`.
  * lean: `Born:lippmann_schwinger`, `Born:born_two`, `Born:second_order_element`, `Born:lambda_g_coeff`, `Orderings:two_orderings`, `Orderings:covariant_denominator`, `Grid:plane_wave_sum`, `TreeVertex:linear_field_matrix`, `TreeVertex:hard_conjugate_vanishes`, `TreeVertex:mode_is_one_orbit`, `SoftFromInteraction:radiation_gauge_decomp`, `SoftFromInteraction:emission_cross`, `SoftFromInteraction:soft_from_interaction`, `SoftFromInteraction:emission_amplitude_ne_zero`. Not `Born:resolvent_series`. Not Wick unless M2 is installed.
  * src: `["dyson1949", "lippmann1950", "weinberg1964", "weinberg1995#Section 3.5 and Chapter 6", "peskin1995#Sections 4.2 to 4.4"]`. Add `wick1950` only if M2 is installed.
  * d: `['given-interaction', 'fock-creation-annihilation', 'particle']`.
* Proof paths those arrows need:
  * `given-interaction>tree-rules`: premise. An assumption has no Lean path; `check.js` classifies it as premise.
  * `fock-creation-annihilation>tree-rules`: `TreeVertex.linear_field_matrix` uses `QuantumField.fock_commutator`.
  * `massive-particle-representation>tree-rules`: `TreeVertex.mode_is_one_orbit` uses `Wigner.shell_is_one_orbit`.
* `soft-emission-factor`: d becomes `['tree-rules', 'particle']`. The existing path `massive-particle-representation>soft-emission-factor` is `Links.soft_factor_of_particle_in_its_rest_frame` → `Wigner.shell_is_one_orbit` and stays if that theorem stays on the box. x/g: derived for radiation-gauge polarizations; `e + c q` is the reading `polarization-shift` already states. Until M7, the fermion sentence keeps `given-free-field-modes~`.

**`map/data-4.js`.**

* `quantum-electrodynamics`: replace `given-external-leg-factorization~` with `given-interaction~`. M7 would add `DiracTree` names and drop the sentence that the diagram rules are given. Not this session.
* `one-photon-coulomb-law`: name `H_C` in g, cited at Weinberg chapter 8. Context from `flat-spacetime-maxwell` is allowed (upstream). d may become `['quantum-electrodynamics', 'tree-rules', 'electric-repulsion-gravitational-attraction']` only after the B9-1 tie exists as a real proof path. Add `CoulombGauge:coulomb_plus_transverse` only when M6 is installed. Rewrite g so it no longer says the sign "is taken as given", and keep the test-function remark. Do not claim B9-2 is closed by the identity alone.

**`map/formal.js`.** Regenerated by `tools/check.js`. Replace the three `given-external-leg-factorization>` keys when the boxes change. `tools/mksources.py` runs at install, not now.

**`map/sources.js`.** Add `dyson1949`, `wick1950`, `lippmann1950`, and optionally `isserlis1918`, with the DOIs in §3. `peskin1995` already uses the 2018 DOI; do not change the key.

**TODO.md**, by text, still open after this session:

* Table row `given-external-leg-factorization` | "Derive the tree rules from a specified interaction and the Dyson series." Rewrite at install: the tree rules are the draft milestones; the Dyson coefficient is not the T element; spin ½ is M7.
* The sentence "The tree rules remain the `given-external-leg-factorization` item." inside the one-particle `lattice_fock_model` item. Point it at M7, not at a ticked box.
* The open item that begins `` `given-external-leg-factorization`. A carrier attaches to one line `` and says "The vertex is the coupling the covariant derivative adds. Derive both from the field already built." Rewrite that sentence. The vertex in this plan is the local coupling chosen to reproduce Weinberg's 1964 on-shell vertex. The covariant-derivative coupling is `local-phase-invariance`, and using it here would cycle. Do not tick the item just because M5 exists: the item asks for a derivation from the field already built, and the propagator half is still tied to `given-interaction` (b).
* Audit text `` `one-photon-coulomb-law`: add `electric-repulsion-gravitational-attraction` to d, or tie `QEDScattering.static_exchange` to `Links.coulomb_weight_from_maxwell_equation` and `Links.like_charges_repel_and_masses_attract` (audit B9-1). `` Not ticked now.
* There is no audit-B9-2 line in the present TODO.md. Do not tick one by an old line number. If it is restored, its content is the Coulomb-gauge Hamiltonian, and M6 does not close it alone.
* New open items, at install, not now: the `iε` reading (item b); pole dominance for a non-contact hard amplitude (Weinberg 1964); M7a spin sums; `H_C` as an input of `one-photon-coulomb-law`.

## Resolved

- M6 sign: `coulomb_plus_transverse` had transverse exchange plus `J'0 J0/|k⃗|²` equal to `-exchange`, with the sign left for later. It is now `J'0 J0/|k⃗|² - (transverse sum)/ksq k = QEDScattering.exchange`, and the static case `J⃗ = 0`, `k0 = 0` is `+q₁q₂/|k⃗|²`.
- M3 contact term: `wrong_sign_leaves_contact` claimed a leftover `c•γ0`. The boson sign differs from the covariant numerator by `(K/ω - γ0)/(P0+ω)`. That identity is `wrong_sign_not_covariant`. The spin-statistics sentence is removed; the fermion minus sign is an input until M7a.
- M1b factor: the second-order Dyson coefficient is not the T element. On shell `switched_pair` carries `1/(2η)`. The tie is `dyson_first_order`, `-i ∫_{≤0} = 1/(E_i - E_n + iη)`, and `T_fi = ⟨f|V|ψ⁺⟩` to second order.
- Radiation gauge: M5 is only for `e⁰ = 0`. Added `radiation_gauge_decomp`. `q·ε = 0` stays in `given-interaction` (c). `e + c q` is the `polarization-shift` reading, not a theorem, because it needs charge conservation.
- M4 vertices: annihilation and the crossed hard element are included, as one `linear_field_matrix`. `Vh` includes the conjugate, and `hard_conjugate_vanishes` says that term is zero at order `λg` for distinct species.
- `NoUmklapp`: `π` uses `ZMod.valMinAbs`, and the Prop requires both `π(k+q) = π k + π q` and `π(-(k+q)) = -(π k + π q)`.
- Witness types: `RadiationGauge` is witnessed by real `![1,0,0,1]` and `HigherSpin.pol`, not by complex `HigherSpin.qUp`. With `N = 8`, `|π q| = 2π/8`. The nonzero amplitude puts the incoming particle at rest with mass `ω_b(π q) + |π q|`, so `E_i = E_f`.
- Critical path: M4 no longer calls M2. M4b proves coefficients with `MvPolynomial.coeff`. M2 stays off the path. The path is M1, M3, M4a, M4b, M5.
- Map rows: not edited here. `free-lattice-field` is dropped from `d` because `free-lattice-field>tree-rules` has no proof path. Install layout: `fock-creation-annihilation` to row 12 (column must move), `tree-rules` at 13, `soft-emission-factor` at 14, descendants of `soft-emission-factor` down by 2. Paths: premise `given-interaction`, `fock_commutator`, `Wigner.shell_is_one_orbit`.
- TODO lines: citations are by the item's text, not by line number. Nothing is ticked now. The "covariant derivative" sentence has to be rewritten, not merely checked off.
- B9-2: M6 does not discharge it. `H_C` is an input of `one-photon-coulomb-law`, from Weinberg chapter 8, not item (a). The audit reduces to `⟨H_C⟩` plus a vanishing transverse exchange at `J⃗ = 0`.
- M1 scope: `resolvent_series` needs `‖V G0‖ < 1` and is kept out of `tree-rules`. Fock is not given that norm. `lambda_g_cross` and `lambda_g_coeff` are the bilinearity lemmas, on a `ℂ`-algebra, not a Fock definition.
- Estimates: M4 is split into M4a and M4b at 10-15 h, M5 is 8-12 h, and M7 waits on M7a (`Σ u ū`, `Σ v v̄`) at about 15-20 h together. M7 is not started.
- Citations: `peskin1995` is named as the 2018 CRC reissue. Item (a) is a local coupling chosen to reproduce the 1964 on-shell vertex, not that vertex derived from a local coupling. The unverified chapter-6 remark is deleted.
- Place of the files: milestones are under `lean/drafts/vertex/`. M1 is `Born.lean` there. `lean/FromAxioms/` is untouched.
- Left as the second reader had them: the scalar ordering identity and the factor `-λ`; the Mathlib names and the library names listed in the old "checked and fine" note; the 43/29 count; `fock-creation-annihilation`, `free-lattice-field` and `given-free-field-modes` are not descendants of `soft-emission-factor`.
