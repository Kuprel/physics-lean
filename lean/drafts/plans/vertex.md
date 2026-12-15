# Plan: replace `given-vertex` with a specified interaction and a theorem

Key: vertex. Status: plan only. Nothing under /Users/kuprel/quantum was edited and no Lean was compiled.

## 1. What the box carries now

`given-vertex` (map/data-2.js:64, k 'as', no `lean`, no `g`) assumes six things at once:

1. the vertex of a spinless line with a spin-1 carrier, `e (p+p')·ε`;
2. the spin-½ vertex `e γ·ε` and the spin-2 vertex `g[ε(p,p')+ε(p',p)]`;
3. the propagator `1/(p²+m²)`, with Dirac's numerator for spin ½;
4. a carrier with `q² = 0` and `q·ε = 0`;
5. which diagrams to add at lowest order: the two orderings for Compton, and one-photon exchange for two charges at rest;
6. that this exchange, with its sign, is the energy between the charges.

It has three direct users:

* `soft-factor` uses it as a premise (formal.js `"given-vertex>soft-factor": premise`).
* `qed` and `coulomb` use it as context (`given-vertex~`).

Through `soft-factor` the 29 checked results rest on it. They include charge, no-spin-three, equivalence, symmetry-group, maxwell, weak-einstein, gauge-principle, lorentz-force, push-pull, curvature-side boxes, planck, bekenstein, area-capacity and H. I recomputed the descendants from `d` in map/data-*.js: 43 boxes in all, 29 of kind `pr`.

The Lean that consumes these rules takes "vertex over propagator" as a formula written into the statement. It never derives it:

* `Soft.scalar_soft_factor_outgoing`, `Soft.scalar_soft_factor_incoming`, `Soft.soft1_from_poles`: the numerator is `e * B (p + (p+q)) ε` and the denominator is `B (p+q)(p+q) + m²`.
* `Soft.fermion_soft_numerator`, `Soft.fermion_soft_factor_outgoing`, `Soft.fermion_soft_factor_scaling`: the Dirac numerator `(slash γ (p+q) + w)`.
* `Soft.graviton_soft_factor_outgoing` and `Soft.graviton_soft_factor_traceless`.
* `Links.spinPoleTerm`, a def: `2 g (e·(p+p')/2)^j / ((p+sq)² + m²)`. `Links.spinPoleTerm_eq` and `Links.spin_soft_factor_from_poles` (= `HigherSpin.soft`) build on it, and so do `Links.no_long_range_force_from_poles`, `Links.gravitonPoleSum` / `gravitonPoleSum_eq` (= `Forces.soft2`) and `Links.soft_factor_of_particle_in_its_rest_frame`.
* `QEDScattering.electron`, `QEDScattering.diagrams` / `compton` (two covariant orderings put in by definition) and `QEDScattering.exchange`. The minus sign in `exchange` is put in by definition; its sign is checked against the field energy by `static_exchange_field_energy`.

Free-field material that is already checked and can be reused:

* QuantumField: `Fock` = `MvPolynomial M ℂ`, `fockRaise`, `fockLower`, `fock_commutator`, `fockLower_one`, `fockRaise_comm`, `fockLower_comm`, `fock_quanta`, `modeEnergy`, `level`, `level_eq`, `fock_energy_monomial`, `fock_levels`, `lattice_fock_model`.
* Fermions: `FermiSpace`, `fermiRaise`, `fermiLower`, `fermiModel_rules`.
* Sources: `sourced_hamiltonian`, `sourceEnergy`, `sourceEnergy_nonpos`.

None of these has an interaction cubic in the fields, and none has perturbation theory.

## 2. The decision: what replaces `given-vertex`

Two changes replace it.

**First, a new checked box `tree-rules`, "Vertex and propagator from the interaction".** Start from a specified local Hamiltonian `H = H0 + V` on the polynomial Fock space. Lean proves three things:

* The order-`λg` term of the T-matrix `V + V G0(E) V`, taken between free states of equal energy, is exactly the sum over lines of vertex over propagator. That is `-λ Σ_n Links.spinPoleTerm j (s n) (g n) (m n) (p n) q e`, and so it equals `-λ HigherSpin.soft j …`.
* The propagator `1/(p²+m²)` comes out of the sum of the two time orderings.
* The vertex `2g(e·p)^j` comes out of a local derivative coupling through the Fourier sum over a periodic grid.

**Second, a smaller assumed box `given-interaction`, "A specified interaction, read at lowest order".** It keeps only what cannot be proved in a finite model:

* (a) The interaction is the stated one. The collision is a contact product `λ Σ_x Π_n φ_n(x)` of distinct charged species. The carrier of spin `j` couples to `j` spatial derivatives of each charged field with its own strength `g_n`. That form is Weinberg's (1964) general form of the emission vertex. Gauge invariance is not assumed: the charges `g_n` are free, and charge conservation is still derived downstream. This matters because `gauge-principle` is a descendant of `soft-factor`, so using it here would make a cycle.
* (b) The amplitude that experiment measures is the lowest-order T-matrix element between free states with equal energy. This is the S-matrix reading of Lippmann-Schwinger and of Weinberg 1995 §3.5: asymptotic states are free, and `iε` is set aside because the pole denominators are kept nonzero.
* (c) The carrier's polarization is spatial and across its momentum, in the given frame (radiation gauge). In Lean this is the Prop `RadiationGauge q e`, with a witness.

So the 29 results would rest on `given-interaction`, which is a strictly smaller assumption, through the new `tree-rules` box. Items 3 and 5 of the list in §1, and the scalar parts of 1, 2 and 4, become theorems.

* The spin-½ vertex is covered by M7.
* The Coulomb sign (item 6) is covered by M6.
* Until M7 lands, the fermion lemmas in `soft-factor` and `qed` keep `given-interaction~` as context, plus `given-field~` for the spinor sums.

### How this proof differs from the literature (and is better for a checker)

The textbook route goes: Dyson series, then Wick's theorem for time-ordered products, then Feynman propagators with `iε`, then a Fourier transform (Peskin-Schroeder §§4.2-4.4; Weinberg ch. 6). We use Weinberg §3.5's own starting point instead, old-fashioned (time-ordered) perturbation theory, which is the resolvent / Born series. We prove an exact finite identity: with the radiation-gauge vertex and on-shell external energies, the two time orderings of each internal line add up to exactly the covariant propagator.

* Scalar case: `(2ω)⁻¹[1/(P0−ω) + 1/(−P0−ω)] = 1/(P0²−ω²) = −1/(P·P+m²)`.
* Dirac case: the leftover `γ⁰` terms cancel exactly, so no contact term is left. The cancellation needs the fermion sign on the antiparticle ordering, which ties back to `spin-statistics`.

What this buys:

* no `iε`, no limits and no distributions;
* Lorentz covariance is not assumed but appears as an identity;
* the result is exact for every carrier momentum, not only soft ones, because the hard vertex is a contact term. With a contact hard vertex there are no non-pole terms to estimate.

Weinberg's summary of ch. 6 notes that old-fashioned perturbation theory hides covariance. Here covariance is recovered term by term. The Dyson series and Wick's theorem are still formalized: M1b and M2 tie the time-dependent route to the same result, as a second derivation.

## 3. Published sources (all verified)

DOIs were checked against Crossref (api.crossref.org) for title, authors and year.

* Dyson, "The Radiation Theories of Tomonaga, Schwinger, and Feynman", Phys. Rev. 75, 486 (1949). doi:10.1103/PhysRev.75.486. Dyson series. New key `dyson1949`.
* Wick, "The Evaluation of the Collision Matrix", Phys. Rev. 80, 268 (1950). doi:10.1103/PhysRev.80.268. Wick's theorem. New key `wick1950`.
* Lippmann and Schwinger, "Variational Principles for Scattering Processes. I", Phys. Rev. 79, 469 (1950). doi:10.1103/PhysRev.79.469. The T-matrix and Born series. New key `lippmann1950`.
* Isserlis, "On a formula for the product-moment coefficient of any order of a normal frequency distribution in any number of variables", Biometrika 12, 134 (1918). doi:10.1093/biomet/12.1-2.134. This is the pairing formula; cite it only if M2 says so. Optional key `isserlis1918`.
* Feynman, "Space-Time Approach to Quantum Electrodynamics", Phys. Rev. 76, 769 (1949). doi:10.1103/PhysRev.76.769. Existing key `feynman1949`.
* Weinberg, "Photons and Gravitons in S-Matrix Theory…", Phys. Rev. 135, B1049 (1964). doi:10.1103/PhysRev.135.B1049. The emission vertex `∝ (p·ε)^j` and soft factors. Existing key `weinberg1964`.
* Weinberg, *The Quantum Theory of Fields I* (CUP 1995). doi:10.1017/CBO9781139644167. Existing key `weinberg1995`. Cite these parts:
  * §3.5: old-fashioned perturbation theory. Confirmed by the Cambridge Core summary of ch. 6, which says it is "described at the beginning of Section 3.5".
  * ch. 6, "The Feynman Rules": Dyson's approach.
  * ch. 8, "Electrodynamics": Coulomb gauge.
  * §13.1: soft photons, already cited by the map.
  * Section numbers inside ch. 6 and ch. 8 were not confirmed online. Cite at chapter level except §3.5 and the §§6.2-6.3 already on the map.
* Peskin and Schroeder, *An Introduction to Quantum Field Theory* (1995). doi:10.1201/9780429503559. Existing key `peskin1995`. §4.2 "Perturbation expansion of correlation functions", §4.3 "Wick's theorem" and §4.4 "Feynman diagrams" were confirmed from a contents scan.

## 4. Named hypotheses (Prop defs), with witnesses

| Name (Lean) | Content | Source | Witness |
|---|---|---|---|
| `TreeVertex.RadiationGauge (q : Fin 4 → ℝ) (e : Fin 4 → ℂ) : Prop` | `e 0 = 0 ∧ q 1 * e 1 + q 2 * e 2 + q 3 * e 3 = 0`. Implies `HigherSpin.mink (Links.complexVec q) e = 0`. | Weinberg 1995 ch. 8; weinberg1964 | `HigherSpin.qUp`, `HigherSpin.pol` = (0,1,i,0) (already defined) |
| `TreeVertex.NoUmklapp (π : G → Fin 3 → ℝ) (k q : G) : Prop` | `π (k + q) = π k + π q`: the grid momenta add like physical momenta on the lines used | model condition, no citation needed | N = 8, `π k = (2π/N)·rep k`, k = q = 1 |
| (used in words, box `given-interaction`) | the T-matrix element is the measured amplitude | lippmann1950; weinberg1995 §3.5 | n/a, a reading |

Energy conservation `E_i = E_f` and nonzero pole denominators (`p·q ≠ 0`) are kinematic hypotheses of the theorems, not new Props. The same is done now in `QEDScattering.compton_ward`.

## 5. Milestones

Each milestone is one Lean file in `lean/FromAxioms/`, a few hours each. The critical path for `soft-factor` is M1, M3, M4, M5. M1b and M2 tie in the Dyson/Wick route. M6 and M7 finish `coulomb` and `qed`.

### M1 `Born.lean`: the resolvent series in a ring and in finite dimensions (3 h)

Reuse from Mathlib:

* `spectrum.resolvent_sub_resolvent` (second resolvent identity) and `Ring.inverse_sub_inverse`;
* `NormedRing.inverse_one_sub` and `NormedRing.inverse_one_sub_nth_order'` (Mathlib/Analysis/Normed/Ring/Units.lean), `geom_series_eq_inverse`;
* `Matrix.mul_apply` and `Matrix.diagonal`.

```lean
namespace FromAxioms.Born
variable {A : Type*} [Ring A]
/-- Lippmann-Schwinger: G = G0 + G0 V G. -/
theorem lippmann_schwinger {G0 G H0 V z : A} (h0 : G0 * (z - H0) = 1)
    (h : (z - (H0 + V)) * G = 1) : G = G0 + G0 * V * G
/-- Two steps of the Born series, exact. -/
theorem born_two … : G = G0 + G0*V*G0 + G0*V*G0*V*G
/-- Neumann series in a complete normed algebra (finite dimensions in use). -/
theorem resolvent_series [NormedRing A] [CompleteSpace A] {G0 V : A} (hG0 : IsUnit …)
    (h : ‖V * G0‖ < 1) : Ring.inverse (… ) = ∑' n, G0 * (V * G0) ^ n
/-- In an eigenbasis of H0 the second-order term is a sum over intermediate states. -/
theorem second_order_element {ι : Type*} [Fintype ι] (E : ι → ℂ) (V : Matrix ι ι ℂ)
    (z : ℂ) (f i : ι) :
    (V * Matrix.diagonal (fun n => (z - E n)⁻¹) * V) f i = ∑ n, V f n * V n i / (z - E n)
/-- On polynomial Fock space: G0(z) divides each monomial by z − level. -/
noncomputable def freeResolvent [Fintype M] (ω : M → ℝ) (z : ℂ) : Module.End ℂ (Fock M)
theorem freeResolvent_monomial : freeResolvent ω z (monomial s c) = (z - level ω s)⁻¹ • monomial s c
theorem freeResolvent_inverse (hz : z ≠ level ω s) :
    (z • 1 - modeEnergy ω fockLower fockRaise) (freeResolvent ω z (monomial s c)) = monomial s c
/-- Order-two term of T between Fock states; `amp` reads a coefficient. -/
noncomputable def secondOrder (V W : Module.End ℂ (Fock M)) (ω) (z) (i f : M →₀ ℕ) : ℂ :=
  MvPolynomial.coeff f (V (freeResolvent ω z (W (monomial i 1))))
```

* Uses `QuantumField.fock_energy_monomial`, `level`, `modeEnergy`.
* Witness: a 2×2 `V` with a nonzero `second_order_element`, and `born_two` on `Matrix (Fin 2) (Fin 2) ℂ`.

### M1b `Dyson.lean`: Dyson's second-order term gives the energy denominators (4 h, optional for the critical path)

Weinberg §3.5 derives old-fashioned perturbation theory from the Dyson series with the interaction switched on slowly. Here it is done for matrix elements.

```lean
theorem switched_pair (a b η : ℝ) (hη : 0 < η) :
    ∫ t₁ in Set.Iic (0:ℝ), ∫ t₂ in Set.Iic t₁,
        cexp ((I*a + η) * t₁) * cexp ((I*b + η) * t₂)
      = 1 / (I*b + η) * (1 / (I*(a+b) + 2*η))
/-- With E_f = E_i, (−i)² times the second-order Dyson coefficient is
    V_fn V_ni /(E_i − E_n + iη) / (stuff) ,  the resolvent element of `Born`. -/
theorem dyson_second_order_eq_resolvent …
theorem duhamel [finite-dim] : exp(-itH) = exp(-itH0) - I • ∫ s in 0..t, exp(-i(t-s)H0) * V * exp(-isH)
```

* Reuses `integral_exp_mul_complex_Iic`, `integral_exp_mul_complex_Ioi`, `NormedSpace.exp`, `hasDerivAt_exp_smul_const` and `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
* Witness: a numeric 2-level instance.

### M2 `Wick.lean`: Wick's theorem on polynomial Fock space (5 h)

```lean
variable {M : Type*} [Fintype M] [DecidableEq M]
/-- A field linear in the modes. -/
noncomputable def lin (u : (M → ℂ) × (M → ℂ)) : Module.End ℂ (Fock M) :=
  ∑ k, u.1 k • fockLower k + u.2 k • fockRaise k
noncomputable def vev (X : Module.End ℂ (Fock M)) : ℂ := MvPolynomial.constantCoeff (X 1)
def contraction (u v : (M → ℂ) × (M → ℂ)) : ℂ := ∑ k, u.1 k * v.2 k
/-- Recursive pairing sum, terminating on length. -/
noncomputable def wick : List ((M → ℂ) × (M → ℂ)) → ℂ
theorem vev_prod_eq_wick (us : List _) : vev ((us.map lin).prod) = wick us
theorem wick_odd (h : Odd us.length) : wick us = 0
/-- Fields in the interaction picture and the time-ordered contraction. -/
noncomputable def fieldAt (ω : M → ℝ) (c : M → ℂ) (t : ℝ) : (M → ℂ) × (M → ℂ)
theorem interaction_picture (t) : e^{iH0t} a_k e^{-iH0t} = e^{-iω_k t} a_k   -- on monomials
theorem feynman_contraction (t s) : contraction (fieldAt ω c (max t s)) (fieldAt ω c (min t s))
    = ∑ k, c k * c k * cexp (-I * ω k * |t - s|)       -- the Feynman propagator in time
```

* Proof: by induction, move the annihilation part right with `QuantumField.fock_commutator`. Also uses `fockLower_one`, `MvPolynomial.constantCoeff_X`, `fockRaise_apply` and `fockLower_apply`.
* Matrix elements between Fock states are vevs once the external modes are added as extra `lin` factors (`matrix_element_eq_wick`). M5 uses this for `⟨n|V|i⟩`.
* Witness: four fields in two modes, where `wick` has exactly the 3 pairings and two are nonzero.

### M3 `Orderings.lean`: two time orderings add to the covariant propagator (2 h, pure algebra)

```lean
theorem two_orderings (P0 ω : ℝ) (hω : ω ≠ 0) (h₁ : P0 - ω ≠ 0) (h₂ : P0 + ω ≠ 0) :
    (2*ω)⁻¹ * (1/(P0 - ω) + 1/(-P0 - ω)) = 1/(P0^2 - ω^2)
theorem covariant_denominator (P : Fin 4 → ℝ) (m ω : ℝ)
    (hω : ω^2 = P 1^2 + P 2^2 + P 3^2 + m^2) :
    P 0^2 - ω^2 = -(Forces.minkowski P P + m^2)
/-- Spin ½: with the fermion sign on the antiparticle ordering the γ⁰ pieces cancel. -/
theorem two_orderings_spinor {R} [Ring R] [Algebra ℝ R] (γ0 K : R) (P0 ω : ℝ) … :
    (2*ω)⁻¹ • ((P0-ω)⁻¹ • (ω • γ0 + K) - (P0+ω)⁻¹ • ((-ω) • γ0 + K))
      = (P0^2 - ω^2)⁻¹ • (P0 • γ0 + K)
theorem two_orderings_dirac … : … = -(QEDScattering.electron m P)   -- with γ0 = Soft.g0 conventions
/-- With the boson sign instead, a γ⁰ term with no pole is left over: covariance needs the fermion sign. -/
theorem wrong_sign_leaves_contact … : … = (P0^2-ω^2)⁻¹ • (P0 • γ0 + K) + c • γ0, c ≠ 0
```

* Reuses `Soft.slash`, `Soft.dot`, `Soft.gam`, `QED.dot_expand`, `QEDScattering.electron`, `QEDScattering.dirac_factor`, `Forces.minkowski_apply`.
* Witness: concrete numbers, e.g. P0 = 2, ω = 1.

### M4 `TreeVertex.lean`: a local interaction and its vertices (6 h)

The model:

* **Grid and modes.** The grid is `G := ZMod N × ZMod N × ZMod N`, with plane waves `ψ k x := ZMod.stdAddChar (k ⬝ x)`. The physical momentum is `π : G → Fin 3 → ℝ`. Modes are `inductive Mode (ι) | part (n : ι) (k : G) | anti (n : ι) (k : G) | carrier (k : G)`, and the Fock space is `Fock (Mode ι)`.
* **Free energy.** `H0` is `modeEnergy ω` with `ω (part n k) = ω (anti n k) = √(‖π k‖² + m n²)` and `ω (carrier k) = ‖π k‖`.
* **Derivative.** The spectral derivative is `D v ψ_k = I * (v ⬝ π k) • ψ_k`.
* **Fields.** `φ n x = Σ_k N(n,k) • (ψ k x • a(part n k) + conj (ψ k x) • a†(anti n k))`, and the carrier field `h_e x` carries `e^{⊗j}`.
* **Interaction.** `Vh := λ Σ_x Π_n φ_n^{(s n)}(x)` and `Ve := Σ_n g_n Σ_x (h_e(x) * T_n(x) + h.c.)`, where `T_n` puts `j` directional derivatives on `φ_n†` and on `φ_n` with the symmetric sign choice.

```lean
theorem plane_wave_sum (a b c : G) : ∑ x, ψ a x * ψ b x * conj (ψ c x)
    = if a + b = c then (Fintype.card G : ℂ) else 0        -- AddChar.sum_eq_ite, isPrimitive_stdAddChar
theorem emission_vertex (hR : RadiationGauge q e) (hU : NoUmklapp π k q) :
    ⟨part n (k+q) ← part n k, carrier q⟩ matrix element of Ve
      = g n * N… * card G * (2 * (spatialDot e (π k))^j)
theorem pair_vertex … : ⟨part n k, anti n (-(k+q)), carrier q ← vacuum⟩ = same value
theorem hard_vertex … : ⟨Vh⟩ between the external states = λ * Π N… * card G
```

* Reuses Mathlib `AddChar.sum_eq_ite`, `ZMod.isPrimitive_stdAddChar` and `MvPolynomial.pderiv_monomial`. From QuantumField it reuses `fock_commutator`, `fockRaise_comm` and `fockLower_comm`, and from M2 `matrix_element_eq_wick`.
* `spatialDot e (π k) = HigherSpin.mink e (complexVec p)` when `e 0 = 0`, and that is the numerator of `Links.spinPoleTerm`.
* Witness: N = 8 with one in-line and one out-line species, where `emission_vertex` is nonzero.

### M5 `SoftFromInteraction.lean`: the order-λg T-matrix element is the soft sum (6 h)

```lean
/-- The mixed second-order term: hard then emission, plus emission then hard. -/
noncomputable def emissionAmp … : ℂ :=
  Born.secondOrder Ve Vh ω E i f + Born.secondOrder Vh Ve ω E i f
theorem emission_orderings (n) : the contribution of line n equals
    vertex * (2ω')⁻¹ * (1/(P0-ω') + 1/(-P0-ω')) * hard             -- the two orderings
theorem emission_amplitude (hE : E_i = E_f) (hR : RadiationGauge q e) (hU : ∀ n, NoUmklapp …)
    (hpole : ∀ n, Forces.minkowski (p n) q ≠ 0) :
    emissionAmp … = extNorm … * (-λ) * ∑ n, Links.spinPoleTerm j (s n) (g n) (m n) (p n) q e
theorem soft_from_interaction … :
    emissionAmp … = extNorm … * (-λ) *
      HigherSpin.soft j (fun n => (s n : ℂ) * g n) (fun n => complexVec (p n)) (complexVec q) e
theorem soft1_from_interaction … : (j = 1, real e) … = extNorm * (-λ) * Forces.soft1 Forces.minkowski s g p q ε
theorem emission_amplitude_ne_zero : explicit two-line instance with q = HigherSpin.qUp, e = HigherSpin.pol
```

* Reuses M3 `two_orderings` and `covariant_denominator`, M4, `Links.spinPoleTerm_eq`, `Links.spin_soft_factor_from_poles`, `Soft.soft1_from_poles` and `Links.gravitonPoleSum_eq`. For j = 2 with `e ⊗ e` it uses `Soft.graviton_polarization_exists`, or `HigherSpin.pol`, which is null, so it has zero trace.
* The result is exact for every `q`. The soft limit is not needed.

### M6 `CoulombGauge.lean`: the Coulomb energy and its sign (4 h; finishes `coulomb`, audits B9-1 and B9-2)

```lean
/-- Transverse projector. -/
def transverse (k : Fin 4 → ℝ) (i j : Fin 3) : ℝ := δ i j - k i k j / |k⃗|²
/-- Instantaneous Coulomb term plus transverse photon exchange = the covariant exchange,
    for conserved currents. -/
theorem coulomb_plus_transverse (k J J') (hc : kdot k J = 0) (hc' : kdot k J' = 0)
    (hk : ksq k ≠ 0) (hs : |k⃗|² ≠ 0) :
    (∑ i j, J' i * transverse k i j * J j) / ksq k + J' 0 * J 0 / |k⃗|²
      = -QEDScattering.exchange ξ k J J'         -- sign to be fixed in the file
/-- Solving Gauss's law −∇²A₀ = ρ puts ½ ρ G ρ into H; its cross term is +q₁q₂/|k|². -/
theorem gauss_constraint_energy … = QEDScattering.static_exchange …
```

* Reuses `QEDScattering.exchange_conserved`, `static_exchange`, `static_exchange_field_energy`, `Links.coulomb_weight_from_maxwell_equation`, `Links.like_charges_repel_and_masses_attract` and the `Forces.ksq` / `kdot` lemmas.
* Transverse photons reach the energy through the two orderings of M3.

### M7 `DiracTree.lean`: the spin-½ line (8 h, later)

* **Model.** Dirac modes on `QuantumField.FermiSpace`, with spinors from the `given-field` spin sums. The interaction is `V = e Σ_x ψ̄ γ^i ψ A_i`.
* **Compton.** The order-e² T element for Compton equals `QEDScattering.compton` (the two covariant diagrams). This uses `two_orderings_dirac` and the fermion sign.
* **Soft factor.** The fermion soft factor equals `Soft.fermion_soft_factor_outgoing`.
* **Effect.** This retires the remaining context uses.

## 6. Risks

* **Fock bookkeeping cost (M4/M5).** The matrix elements of cubic operators on `MvPolynomial (Mode ι G) ℂ` are where the hours go. Keeping species distinct and every mode singly occupied avoids Bose factors. If `simp` on `pderiv`/`monomial` is slow, prove a single `matrix_element_eq_wick` (M2) and use only that.
* **Umklapp.** On a periodic grid the momentum labels add mod N. Physical additivity is the hypothesis `NoUmklapp`, and the witness uses small momenta.
* **The model is not `QuantumField.lattice_fock_model`.** The dispersion here is continuum `√(π²+m²)` with a spectral derivative, not the nearest-neighbour `ringK`. The box must say so. An optional tie: show `φ` obeys the spectral Klein-Gordon equation with `QuantumField.rate`.
* **Radiation gauge is frame-dependent.** The derived amplitude is `M·e` for spatial transverse `e`, with `M^μ = Σ s g p^μ (e·p)^{j−1}/(p·q)` covariant. `polarization-shift` still needs its own reading, which it already states in `g`. The new box must not claim covariance of `e`.
* **Scope.** The hard process is a contact vertex. Weinberg's theorem covers any hard amplitude through pole dominance. The exact identity is stronger for this model and narrower in scope, so the `g` line must say "for a contact collision".
* **Signs and factors of i.** The overall `−λ`, and `T` versus `iT`, must match `Links.spinPoleTerm` and `QEDScattering` (where overall factors of i are stripped). Fix them once in M5's `extNorm` docstring.
* **Wick recursion.** Termination on `eraseIdx` needs `termination_by us.length` and a length lemma.
* **Map cycle check.** `tree-rules` may depend on `fock` and `free-field`, whose ancestors (checked) contain no descendant of `soft-factor`. It must not depend on `gauge-principle` or `maxwell`, which are descendants. Rows: `fock` is row 13 and `soft-factor` row 12, so the layout may need moving.

## 7. Map and TODO changes when done

**map/data-2.js**

* Replace box `given-vertex` with `given-interaction` (k 'as'), keeping the same position. `math` and `x` hold items (a), (b) and (c) of §2 in plain words. `src`: `["weinberg1964", "lippmann1950", "weinberg1995#Section 3.5"]`. `d: []`.
* Add box `tree-rules` (k 'pr') between it and `soft-factor`.
  * x: "Take the stated interaction on the Fock space of free particles. The two orders in time of each internal line add to one over `p²+m²`, and the local derivative coupling gives the vertex `2g(e·p)^j`. So the lowest-order emission amplitude is exactly the sum over lines of vertex over propagator."
  * lean: `Born:lippmann_schwinger`, `Born:second_order_element`, `Orderings:two_orderings`, `Orderings:covariant_denominator`, `TreeVertex:plane_wave_sum`, `TreeVertex:emission_vertex`, `TreeVertex:pair_vertex`, `SoftFromInteraction:emission_amplitude`, `SoftFromInteraction:soft_from_interaction`, `SoftFromInteraction:emission_amplitude_ne_zero`, plus `Wick:vev_prod_eq_wick` and `Dyson:switched_pair` if done.
  * src: `["dyson1949", "wick1950", "lippmann1950", "weinberg1995#Section 3.5 and Chapter 6", "peskin1995#Sections 4.2 to 4.4"]`.
  * d: `['given-interaction', 'fock', 'free-field']`.
* `soft-factor`:
  * d becomes `['tree-rules', 'particle']`;
  * x adds "Lean derives vertex over propagator from the interaction (tree-rules) for a spinless line and a carrier of any spin";
  * add `SoftFromInteraction:soft1_from_interaction` to lean;
  * until M7, the fermion sentence says the spin-½ vertex is taken from `given-interaction`, and d adds `given-field~`.

**map/data-4.js**

* `qed`: replace `given-vertex~` with `given-interaction~`. After M7, with `tree-rules`, add `DiracTree:*` and drop "the rules that say which diagrams to add are taken as given" from g.
* `coulomb`: after M6, d becomes `['qed', 'tree-rules', 'push-pull']`. Add `CoulombGauge:coulomb_plus_transverse` and `CoulombGauge:gauss_constraint_energy`. Rewrite g: drop "is the rule of the lowest order. It is taken as given" and keep the test-function remark.

**map/formal.js**: replace `"given-vertex>soft-factor"`, `"given-vertex>qed"` and `"given-vertex>coulomb"`. Rerun tools/check.js and tools/mksources.py.

**map/sources.js**: add `dyson1949`, `wick1950`, `lippmann1950`, and optionally `isserlis1918`, with the DOIs in §3.

**TODO.md**

* Table row `given-vertex` (line 67): becomes `given-interaction` | "The interaction and the S-matrix reading remain. Vertex, propagator and diagram sum are proved in `SoftFromInteraction` for spinless lines; spin ½ is `DiracTree`."
* Tick `- [ ] given-vertex.` (line 186) once M5 lands, and add a new open item for M7.
* Line 164 ("The tree rules remain the `given-vertex` item"): point it to M7.
* Line 463 (coulomb, B9-1) and line 603 (qed/coulomb, B9-2): tick after M6.
* Add open items:
  * `iε` and the infinite-volume S-matrix reading (box `given-interaction`, item b);
  * the general hard amplitude by pole dominance (Weinberg 1964), beyond a contact collision.

## Skeptic's findings, to fix before proving

A second reader checked this plan against the sources and the library and did not pass it.
Fix each point in the plan before starting its milestones.

- M6 coulomb_plus_transverse has the wrong sign on the Coulomb term, so the statement is false as written, and 'sign to be fixed in the file' is not acceptable in a plan. With the mostly-plus metric and kdot k J = 0: J'·J/k² = (Σ J'_i P_ij J_j)/ksq k − J'0 J0/|k⃗|². Since QEDScattering.exchange_conserved gives exchange = −kdot J' J / ksq k, the correct theorem is `J' 0 * J 0 / |k⃗|² − (∑ i j, J' i * transverse k i j * J j) / ksq k = QEDScattering.exchange ξ k J J'`. Check: J⃗ = 0 and k0 = 0 reproduce static_exchange's +q1q2/|k⃗|².
- M3 wrong_sign_leaves_contact is false. With the + (boson) sign, (2ω)⁻¹[(P0−ω)⁻¹(ωγ0+K) + (P0+ω)⁻¹(−ωγ0+K)] = (P0²−ω²)⁻¹((P0/ω)K + ωγ0). That differs from the covariant (P0²−ω²)⁻¹(P0γ0+K) by (K/ω − γ0)/(P0+ω). The leftover is a non-covariant pole term that depends on K, not c•γ0. Fix: state that difference exactly (wrong_sign_not_covariant). Also say in the text that two_orderings_spinor is the same partial-fraction identity as the scalar case, (Lagrange interpolation of a numerator linear in P0). 'Needs the fermion sign' holds only after Σ v v̄ = −N(−ω) is fixed by convention in M7. So drop the claim that M3 alone 'ties back to spin-statistics'.
- M1b dyson_second_order_eq_resolvent, as sketched, is wrong by a factor. switched_pair is correct, but on shell (a+b = 0) it gives (1/(ib+η))·(1/(2η)). The half-range second-order Dyson coefficient therefore carries a divergent 1/(2η), and the first-order term carries 1/η. It does not equal V_fn V_ni/(E_i−E_n+iη) 'divided by stuff' uniformly. Fix: tie Dyson to the resolvent through the first-order state amplitude. Theorem: −i∫_{Iic 0} e^{(i(E_n−E_i)+η)t} dt · V_ni = V_ni/(E_i−E_n+iη), using integral_exp_mul_complex_Iic. Then define T_fi = ⟨f|V|ψ⁺⟩ to second order (Gell-Mann-Low, Weinberg §3.5). Do not claim a direct equality between the second-order Dyson coefficient and the T element.
- Radiation gauge versus what downstream uses. M5 derives the amplitude only for e with e⁰ = 0. The charge, no-spin-three and equivalence proofs evaluate HigherSpin.soft / Forces.soft1 at e + c q, where e⁰ ≠ 0. For any transverse e = e_rad + c q, soft(e) = soft(e_rad) + c·Σ s g (j = 1). The derived amplitude matches the formula off radiation gauge only if charge is conserved, so that extension is not derived. Fix: (1) add a lemma radiation_gauge_decomp: q null, q0 ≠ 0, mink q e = 0 ⇒ ∃ e_rad c, RadiationGauge q e_rad ∧ e = e_rad + c•q. (2) State in soft-factor's x/g that the box is derived for radiation-gauge polarizations, and that values at e + c q are the same formula in another frame, which is the reading polarization-shift already assumes. (3) Do not list 'q·ε = 0' (item 4) among the inputs that become theorems: it moves into given-interaction (c).
- M4 is missing vertex types. Ordering 2 for an incoming line (s = −1) needs the pair-annihilation element ⟨carrier q ← part n p, anti n (q−p)⟩, and the plan has only emission_vertex and pair_vertex (creation). Ordering 2 also needs the crossed hard element, where Vh annihilates an antiparticle instead of creating particle n. Fix: add annihilation_vertex and hard_vertex_crossed (or one lemma for a general linear-field matrix element that covers all four). Also say Vh includes + h.c. (Hermitian H), and prove that the h.c. term does not contribute at order λg for distinct species.
- NoUmklapp is too weak, and its witness map is wrong. The pair orderings use mode anti n (−(k+q)), whose energy and derivative factor need π(−K) = −π K. With π k = (2π/N)·rep k and rep in [0, N), π(−k) ≠ −π k. Fix: define π with symmetric representatives (ZMod.valMinAbs). Make NoUmklapp π k q := π (k+q) = π k + π q ∧ π (−(k+q)) = −(π k + π q), and include the negated lines in the hypothesis.
- Witness types do not match. RadiationGauge takes q : Fin 4 → ℝ, but HigherSpin.qUp is Fin 4 → ℂ, so use the real ![1,0,0,1] (or Links.complexVec of it) with HigherSpin.pol. In M5 the physical q must be π of a grid momentum: with N = 8, |π q| = 2π/8, not 1. So emission_amplitude_ne_zero cannot use qUp literally; it must rescale, or state the witness for q = (|π q|, π q). The witness must also satisfy E_i = E_f exactly with √ dispersion. Say how: masses are free, so put the in-particle at rest and set its mass to ω_b(π q) + |π q|.
- Critical path and dependency order are inconsistent. §5 names the critical path as M1, M3, M4, M5, but M4 uses M2 matrix_element_eq_wick. Either put M2 on the critical path (and in tree-rules' lean list, which now marks Wick 'if done'), or have M4 prove its matrix elements directly with MvPolynomial.coeff and pderiv_monomial.
- The map change breaks map/tools/check.js. Line 37 requires every arrow to go down (from.r < to.r). fock is row 13 and free-field row 14, so tree-rules must sit at row ≥15 and soft-factor (row 12) at ≥16. That shifts all 43 of soft-factor's descendants, which is not a minor 'rows may need moving'. In addition, step 5 of check.js needs a Lean proof path for every checked arrow. tree-rules uses only Fock types, not a free-field theorem (its dispersion is the continuum one, not ringK), so free-field>tree-rules has no path. Fix: drop free-field from d unless M4 proves the optional spectral Klein-Gordon tie. Use d: ['given-interaction', 'fock', 'particle'], each with a named proof path. Plan the re-layout explicitly: move fock to row 12, put tree-rules at 13 and soft-factor at 14, and shift descendants by 2. Or give a layout script step.
- The TODO line numbers are stale. The plan cites lines 67, 164, 186, 463 and 603, but the current TODO.md has the given-vertex table row at 106, the 'tree rules remain' text at 203, the '- [ ] `given-vertex`.' item at 225, coulomb B9-1 at 502 and qed/coulomb B9-2 at 642. Refer to items by text anchor, not line number. Also, the existing TODO item (225) asks for 'the coupling the covariant derivative adds'. The plan rightly avoids gauge-principle (cycle), but it must rewrite that item's text to say so, not only tick it.
- M6 overclaims discharging B9-2. The Coulomb-gauge Hamiltonian (H_C = ½ρ G ρ from Gauss's law, plus transverse coupling; Weinberg ch. 8) is an interaction that given-interaction (a) does not contain. gauss_constraint_energy is classical and close to the existing static_exchange_field_energy. Fix: name the Coulomb-gauge QED Hamiltonian as an input of coulomb, either context from maxwell/gauge-principle (both upstream of coulomb, so no cycle) or an explicit given-interaction item. Say that B9-2 reduces to 'the first-order energy shift is ⟨H_C⟩' plus 'transverse exchange vanishes for J⃗ = 0'. Weinberg ch. 8 shows that the Coulomb term cancels the non-covariant part of the propagator; cite it at chapter level as planned.
- The scope of the M1 Born/Neumann theorems should be stated. resolvent_series needs ‖V G0‖ < 1 in a complete normed algebra and does not apply to the Fock model (MvPolynomial, no norm, unbounded V). Keep it out of tree-rules' claims. Also add a lemma that the λg coefficient of ⟨f|(V + V G0 V)|i⟩ with V = Vh + Ve is secondOrder Ve Vh + secondOrder Vh Ve, by bilinearity. Without it, emissionAmp 'is the T-matrix element' only by definition.
- The effort estimates for the Fock-heavy milestones are low. M4 (6 h) must build the grid, fields as double sums over G, four vertex types and crossed hard elements on MvPolynomial (Mode ι G), and M5 (6 h) must show that every other monomial of Vh(i) and Ve(i) has zero f-coefficient. Expect M4 at 10-15 h and M5 at 8-12 h; split M4 into M4a (grid, plane_wave_sum, fields) and M4b (a general matrix element of a product of linear fields). M7 (8 h) also needs concrete Dirac spinor sums Σ u ū and Σ v v̄. None exist in the library (only the SpinStatistics parity lemmas), so add them as a milestone or raise the estimate to about 15-20 h.
- Two citation points; all DOIs resolve on Crossref with the right authors and years. (1) peskin1995's DOI 10.1201/9780429503559 is the 2018 CRC reissue (Crossref year 2018). That is fine because the existing key uses it, but cite the section numbers against that edition. (2) weinberg1964 derives the on-shell vertex ∝ (p·ε)^j from Lorentz invariance, not from a local derivative coupling. Word given-interaction (a) as 'a local coupling chosen so that it reproduces Weinberg's (1964) on-shell vertex', not 'Weinberg's 1964 vertex form'. The plan's 'Weinberg's summary of ch. 6 notes that OFPT hides covariance' is unverified: drop it, or cite only the confirmed §3.5.
- Checked and fine: all named Mathlib declarations exist (spectrum.resolvent_sub_resolvent, Ring.inverse_sub_inverse, NormedRing.inverse_one_sub, inverse_one_sub_nth_order', geom_series_eq_inverse, integral_exp_mul_complex_Iic/Ioi, AddChar.sum_eq_ite, ZMod.isPrimitive_stdAddChar, MvPolynomial.pderiv_monomial, MvPolynomial.constantCoeff_X, hasDerivAt_exp_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt). So do the library ones (Links.spinPoleTerm with vertex 2g(e·(p+p')/2)^j over (p+sq)²+m², spinPoleTerm_eq, spin_soft_factor_from_poles, complexVec, HigherSpin.mink/soft/qUp/pol, Forces.soft1/minkowski_apply/ksq/kdot, QEDScattering.electron = (p·p+m²)⁻¹(p̸+im), exchange, compton, Soft.slash/dot/gam/g0, QED.dot_expand, QuantumField Fock/fockRaise/fockLower/fock_commutator/level/modeEnergy/fock_energy_monomial/FermiSpace). two_orderings and covariant_denominator are correct: the sum is −1/(P·P+m²), hence the −λ. The 43/29 descendant count and the cycle check (fock, free-field and given-field are not descendants of soft-factor) are confirmed.
