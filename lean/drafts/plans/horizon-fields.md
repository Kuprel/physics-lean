# Plan `horizon-fields`: prove the three facts of `given-horizon-thermometry`

Key: horizon-fields. Status: plan only, revised after one skeptic's review. Nothing under
/Users/kuprel/quantum was edited and no Lean was compiled. TODO references are to the committed TODO at
HEAD f8c6233 ("Finish the six partly fixed audit findings ..."), which moved while this plan was written.

## 1. What the box carries now

`given-horizon-thermometry` (map/data-3.js:95, k 'as', c 12.0, r 11, src kubo1957, haag1967, birrell1982,
lean `Unruh:inertial`, `Unruh:kmsTemperature`, d []) assumes three facts, which are also listed in the
docstring of Unruh.lean ("What is taken as given"):

1. The vacuum two-point function of a massless field is `1/(4π² · interval)`.
   In Lean this is the definitions `Unruh.inertial` and `Unruh.vacuumOnWorldline`, together with the
   reading of `Unruh.vacuumOnWorldline_eq_interval` as "this is the field's function".
2. KMS: a two-point function that is even and repeats in imaginary time with period `P` belongs to a
   state at temperature `ħ/(k_B P)`. In Lean this is the definition `Unruh.kmsTemperature` and the docstring of
   `Unruh.thermal` ("the two-point function of a massless field at rest in a heat bath").
   The `kms-boundary-condition` box adds a caveat: `Thermal.unruh_kms_relation` reads `s ↦ -s` as the swap of the two
   insertions, "that reading is not proved here" (also in the docstrings of `unruh_kms_relation` and
   `unruh_kms_period`, Thermal.lean:283-287 and 478-482).
3. The counting rule: an observer counts `β²` quanta in a mode with `α² - β² = 1`, with `α`, `β` the sizes
   of the mode on the two sides after continuation "in the direction that positive frequency picks (in Lean,
   the principal branch)". `Unruh.planck_from_bogoliubov`, `planck_from_modes`, `unruh_mode_ratio`,
   `planck_at_unruh_from_modes`, `Thermal.mode_at_unruh(_from_modes)` and the untracked `ModeCount` use it.

Users. Only arrow out: `given-horizon-thermometry>horizon-temperature` (premise). Recomputed from `d` in map/data-*.js
(merging patches by id): the 10 checked descendants are `horizon-temperature`, `kms-boundary-condition`, `thermal-boson-occupation`, `jacobson-einstein-equation`,
`hawking-temperature`, `black-hole-area-entropy`, `capture-record-bound`, `H`, `horizon-bound-equality`, `bits` (plus open boxes
`planck-scale-physics`, `information-paradox`, `our-universe`, `theory-of-everything`). `cardy-btz-entropy`,
`given-cardy-state-count` and `hawking-page-transition` do not rest on it on the map.

`given-stationary-horizon-correlator` (the black hole's state is the one empty to a falling observer) is a separate box and
stays as it is; this plan is about flat space and the accelerated observer.

## 2. What exists and is reused

* Unruh.lean: `interval`, `interval_eq`, `interval_neg`, `vacuumOnWorldline`, `vacuumOnWorldline_eq_interval`,
  `vacuumOnWorldline_neg`, `vacuumOnWorldline_periodic`, `vacuumOnWorldline_kms`, `inertial`, `thermal`,
  `vacuumOnWorldline_eq_thermal` (all `s : ℂ`, needs `c ≠ 0`, `a ≠ 0`), `sum_inv_sq`, `thermal_eq_sum_of_images`,
  `hasSum_images` (needs `0 < s.re`), `kmsTemperature`, `unruh_temperature`, `norm_cpow_I_of_neg`,
  `norm_cpow_I_of_pos`, `mode_weight_ratio`, `planck_from_bogoliubov`, `bogoliubov_exists`, `null_coordinate`
  (`-(a(t - x/c))/c = e^{-aτ/c}`, so `U = t - x/c < 0` on the observer's worldline), `rindler_mode_eq_cpow`,
  `unruh_mode_ratio`, `planck_at_unruh_from_modes`, `unruh_modes_normalizable`.
* Horizon.lean: `obsX c a τ = (c²/a) cosh(aτ/c)`, `obsT c a τ = (c/a) sinh(aτ/c)`.
* Thermal.lean: `gibbs-entropy-maximum`, `partition`, `density`, `density_state`, `evolve`
  (`evolve E ℏ z X = e^{i(E_i - E_j) z/ℏ} X_ij`), `kms_boundary` (its proof uses `density_state`),
  `modeWeight x n = (1 - e^{-x}) e^{-nx}`, `mode_sums`, `modeWeight_eq_gibbs_limit`, `modeMean_eq_gibbs_limit`,
  `unruh_kms_relation`, `unruh_kms_period`.
* QuantumField.lean: `Fock M = MvPolynomial M ℂ`, `fockRaise` (= `X i *`), `fockLower` (= `pderiv i`),
  `fock_commutator` (`[a_i, a_j†] = if i = j then 1 else 0`), `fockLower_one`, `fockRaise_comm`,
  `fockLower_comm`, `commutator_of_combinations`.
* ModeCount.lean (untracked, another session's work): `ModeCount.lower i j α β = α a_i + β a_j†`,
  `raise i j α β = β a_j + α a_i†`, `canonical` (`α² - β² = 1 → [b, b†] = 1`, no `i ≠ j` hypothesis),
  `occupation`, `vacuum_count` (`⟨0|b†b|0⟩ = β²`), `planck_count`, `count_from_modes`, `thermal_modes_exist`.
  This already proves the mean of the counting rule in polynomial Fock space. M4 imports it and adds the full
  distribution, which needs a state that is not a polynomial. This plan does not edit ModeCount (its header
  included); any change there is coordinated with its session. Landauer.lean and DerivativeExpansion.lean are
  unrelated to this box.

Mathlib (checked in lean/.lake/packages/mathlib; the skeptic re-checked every name):

* `integral_exp_mul_complex_Ioi` (ImproperIntegrals.lean:87): `∫_{Ioi c} e^{a x} = -e^{a c}/a` for `a.re < 0`.
* `integral_Ioi_of_hasDerivAt_of_tendsto` (IntegralEqImproper.lean:787).
* `integral_fun_norm_addHaar`, `integrable_fun_norm_addHaar` (Constructions/HaarToSphere.lean:296, 255);
  `EuclideanSpace.volume_ball`, `volume_ball_fin_two` (VolumeOfBalls.lean:398).
* `MeasureTheory.integral_prod` (Integral/Prod.lean:444), `integrable_prod_iff`.
* `MeasureTheory.integral_tsum` (Integral/DominatedConvergence.lean:88).
* `Complex.integral_cpow_mul_exp_neg_mul_Ioi` (Gamma/Basic.lean:372), only for real `r > 0`:
  `∫_{Ioi 0} t^{a-1} e^{-r t} = (1/r)^a Γ(a)`. The complex-`r` case is not in Mathlib.
  `integral_gaussian_complex` (Gaussian/GaussianIntegral.lean:237) is the template for continuing in `r`;
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` and `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`.
* `Matrix.mem_range_scalar_of_commute_single` (Data/Matrix/Basis.lean:376): a matrix commuting with every
  off-diagonal `single i j 1` is scalar.
* `integral_comp_polarCoord_symm` (fallback for M1b).

## 3. The route in plain words

**Fact 1 is a computation, done in 3+1 dimensions without any angular integral.** Write the vacuum
two-point function as the mode integral
`W(z, r) = (1/(2(2π)³)) ∫ d³k e^{-z|k|} e^{i k₁ r} / |k|`, with `z = i s`, `s = t - iε` the complex time
difference and `r` the separation along the first axis (`ħ = c = 1`). For `Re z > 0` everything converges
absolutely. Integrate the two transverse components first in polar coordinates: with `w = √(q² + ρ²)`,
`ρ e^{-zw}/w` is the derivative in `ρ` of `-e^{-zw}/z`, so the transverse integral is `2π e^{-z|q|}/z`.
The last integral `∫ e^{-z|q|+iqr} dq = 2z/(z² + r²)` is two exponentials. The result is
`W = 1/(4π²(z² + r²)) = 1/(4π²(r² - s²))`, which is `1/(4π² · interval)` with the `iε` built in. The
accelerated worldline moves along one axis only, so every pair of its events is separated along that axis,
and no rotation or boost invariance of the measure is needed.
The textbook route (Birrell and Davies 1982) does the angular integral first to get `sin(kr)/(kr)`; with the
same `e^{-εk}` regulator it also converges absolutely. The gain of the cylindrical order is practical: it needs
no spherical coordinates in three dimensions (which Mathlib does not package for this use), only a
two-dimensional radial integral (`integral_fun_norm_addHaar`) and closed-form antiderivatives.
The integrand `e^{-iωs+ik·x}/(2ω(2π)³)` is `u_k(x) conj(u_k(y))` for the plane-wave modes; a finite-mode
Fock lemma (`fock_two_point`) proves `⟨0|φ(x)φ(y)|0⟩ = Σ_k u_k(x) conj(u_k(y))` in the existing polynomial
Fock model through `QuantumField.fock_commutator` and `fockLower_one`, so the integral is the continuum form of
a proved sum.

*Scope of fact 1.* `modeIntegral_tendsto` and `modeIntegral_on_worldline` give the real values
`1/(4π² · interval)` at real, off-coincidence separations (the mode integral takes real `r`, so there is no
mode integral at complexified worldline events). These agree with `Unruh.vacuumOnWorldline 1 a s` at real
`s ≠ 0`. The complex-`s` function used by `vacuumOnWorldline_periodic`, `_kms` and `_eq_thermal` is then the
field's function in the sense of the unique meromorphic continuation of these values (identity theorem); that
uniqueness is a remark, not a planned Lean statement (optional M6b, section 5). With `τ` and `τ'` exchanged,
`modeIntegral_on_worldline` also gives the other operator order, which is the function at `-s`.

**Fact 2 is a theorem for finite systems, an equivalence with Planck's law for one mode, and the KMS
relation, operator order included, for the bath whose function the worldline function equals.**
(a) In a finite system with energies `E`, a state `ρ` of trace 1 satisfying KMS at shift `b` for all operators
is the Gibbs state. Proof: write `A = e^{bH/ℏ}`, so the shifted `X` is `A X A⁻¹`. KMS says
`tr(ρ A X A⁻¹ Y) = tr(ρ Y X) = tr(X ρ Y)` for all `Y`, hence `ρ A X A⁻¹ = X ρ` for every `X`, so
`σ = ρ A` satisfies `σ X = X σ` for every `X`. By `Matrix.mem_range_scalar_of_commute_single` (applied to the
off-diagonal `single i j 1`), `σ` is scalar, so `ρ = c A⁻¹ = c e^{-bH/ℏ}`, and the trace fixes `c`. The
converse is `Thermal.kms_boundary`. With two different levels, the shift then fixes the temperature. This is
the finite-system reason for reading a KMS period as a temperature, the criterion Haag, Hugenholtz and Winnink
took as the definition of equilibrium (HHW 1967; Haag 1996, Chapter V). `Unruh.kmsTemperature` stays a
definition; M2 justifies it, it does not replace it.
(b) For one oscillator of frequency `ω` in a stationary state with mean number `N`,
`⟨q(s)q(0)⟩ = ((N+1)e^{-iωs} + N e^{iωs})/(2ω)`, and the other order is the same at `-s`
(`number_basis_ladder`: `⟨n|a a†|n⟩ = n+1`, `⟨n|a† a|n⟩ = n`). The KMS relation `G(s - iβ) = G(-s)` for all `s`
holds exactly when `N = 1/(e^{βω} - 1)`; comparing the coefficients of `e^{±iωs}` is the whole proof.
(c) The field at rest in a bath with Planck occupation in every mode has the two-point function
`thermalTwoPoint β s r = (2π)⁻³ ∫ d³k modeTwoPoint(n(ω), ω, s) e^{ik₁r}`, convergent for `-β < Im s < 0`.
Its value equals the sum over images `Σ_{m∈ℤ} W(s - imβ, r)`: expand `1 + n = Σ_{m≥0} e^{-mβω}` and
`n = Σ_{m≥1} e^{-mβω}`, swap sum and integral, and apply the closed form of fact 1 term by term with
`z = mβ + is` and `z = mβ - is`. At `r = 0` that is `Unruh.thermal 1 β s` by `Unruh.hasSum_images`, and
`Unruh.vacuumOnWorldline_eq_thermal` gives: the vacuum two-point function along the accelerated worldline
equals the two-point function of an inertial detector in a Planck bath at `T = a/2π`. This is the known
coincidence for a massless field in 3+1 dimensions; it is a statement about functions, not a proof that the
accelerated vacuum is a Planck bath (that is fact 3). The operator order: the swapped correlator of the bath,
`thermalSwapped β s r`, is written from the operator order (per mode, `n + 1` multiplies `u_k(y) conj(u_k(x))`
and `n` multiplies `conj(u_k(y)) u_k(x)`, by `number_basis_ladder`); it converges for `0 < Im s < β`. Two
theorems: `thermalSwapped β s r = thermalTwoPoint β (-s) r` (at `r = 0` the integrands agree pointwise; at
general `r` one term is flipped by `k₁ ↦ -k₁`), and `thermalTwoPoint β (s - iβ) r = thermalTwoPoint β (-s) r`
(pointwise from (b), since `n` is Planck's number in every mode). Together: the KMS relation with the order
swapped, for `0 < Im s < β`. With `vacuum_on_worldline_is_bath` at `s - iβ` (which lies in the strip), the
worldline function shifted back by `iβ` is the swapped correlator of that bath. This settles the `kms-boundary-condition` box's
caveat for the bath, and, through the equality of functions, for `Thermal.unruh_kms_relation`.

**Fact 3: positive frequency fixes the side, and the observer's mode is in a Gibbs state.** Unruh's argument
(Unruh 1976; Crispino, Higuchi and Matsas 2008, Sec. II.C) is that the combination of the observer's modes that
is analytic in the lower half of the complex light-cone plane is a superposition of Minkowski positive-frequency
waves, and that combination has the far-side weight `e^{-πμ}`. Crispino et al. work with `V = t + z`
(left movers), right wedge at `V > 0`; this plan uses the mirror image, `U = t - x`, right wedge `U < 0`, to match
`Unruh.null_coordinate`. Here the argument is an explicit integral: for `ε > 0`,
`P(μ, ε, U) = ∫₀^∞ Ω^{-iμ} e^{-εΩ} e^{-iΩU} dΩ = Γ(1 - iμ)(ε + iU)^{iμ-1}`, the `U`-derivative of the Unruh mode,
built from positive frequencies only. Its boundary value `B(μ, U) = lim_{ε→0⁺} P(μ, ε, U)` exists for `U ≠ 0`,
and `‖B(μ, U)‖ = e^{-πμ} ‖B(μ, -U)‖` for `U > 0`: the far wedge is smaller by `e^{-πμ}`. The theorem is stated
about `B`, defined by the integral; the principal branch of `cpow` appears only inside the proofs (the complex
Gamma integral and the limit). So the ratio `β²/α² = e^{-2πμ}` that `unruh_mode_ratio` gets from the principal
branch is derived from positive frequency. The mirror integral with `e^{+iΩU}` gives `(ε - iU)^{iμ-1}`, the
continuation through the upper half plane: that one is a negative-frequency superposition. This plan does not
prove that no nonzero function is both (Fourier uniqueness for boundary values with a `|U|^{-1}` singularity);
it is not needed for the chain, which only uses that the chosen combination is positive frequency.

Then, per Unruh frequency, the vacuum is the joint vacuum of `A₁ = α b_R - β b_L†` and `A₂ = α b_L - β b_R†`
(Crispino eqs. 2.66-2.67, named hypothesis `PairVacuum`). Solving `A₁ψ = A₂ψ = 0` on two-mode states (the
recursion, eq. 2.75) gives `ψ(n, m) = δ_{nm} t^n/n! ψ(0,0)` with `t = β/α` (eq. 2.76), and the reduced state of the
observer's mode is diagonal with weights `(1 - t²) t^{2n}` for `0 < β < α`, which is `Thermal.modeWeight (-log t²)`
(eq. 2.78). `PairVacuum` is unchanged by scaling `(α, β)`, so the weights need only `0 < β < α`. Its mean is
`t²/(1 - t²)`, which is `β²` exactly when `α² - β² = 1` (the commutator `[A, A†] = 1`, `canonical_iff`); this
agrees with `ModeCount.vacuum_count`. With `t = e^{-πcω/a}` from the boundary ratio, the weights are Gibbs at
`T = ħa/(2πck_B)`. So the counting rule becomes: the full distribution, not only the mean, with the ratio
derived from positive frequency.

## 4. Published sources (each DOI resolved on Crossref; authors, year and pages checked)

* W. G. Unruh, "Notes on black-hole evaporation", Phys. Rev. D 14, 870-892 (1976), doi:10.1103/PhysRevD.14.870.
  Already `unruh1976`. Original Unruh effect and the analyticity argument.
* L. C. B. Crispino, A. Higuchi, G. E. A. Matsas, "The Unruh effect and its applications", Rev. Mod. Phys. 80,
  787-838 (2008), doi:10.1103/RevModPhys.80.787, arXiv:0710.5373. Already `crispino2008`. Equation and section
  numbers below are the journal's (Sec. II.C, eq. 2.60, ...); the arXiv HTML numbers the same items Sec. II.3,
  eq. (60), ..., which I read myself. Used: the two-dimensional example uses `U = t - z`, `V = t + z` (eq. 2.42)
  and works in the `V` sector, right wedge `V > 0`; eq. (2.60) `β^L_{ωk} = -e^{-πω/a} α^{R*}_{ωk}` and
  `β^R_{ωk} = -e^{-πω/a} α^{L*}_{ωk}` (it mixes the R and L coefficients); eqs. (2.61)-(2.62) the
  positive-frequency combinations `G_ω`, `Ḡ_ω`; eqs. (2.63)-(2.65) their inversion and the field rewritten in
  them; eqs. (2.66)-(2.67) `a_R - e^{-πω/a} a_L†` and `a_L - e^{-πω/a} a_R†` annihilate the Minkowski vacuum (what
  `PairVacuum` formalizes); eq. (2.75) the recursion `K_n = e^{-πnω_i/a} K_0` (what `pairVacuum_iff` proves);
  eq. (2.76) the vacuum as `Π_i C_i Σ_n e^{-πnω_i/a}|n,R⟩|n,L⟩`; eq. (2.78) the thermal reduced state; footnote 13:
  the discrete `ω_i` are an approximation (continuous version eq. 2.72, and Sec. II.I on thermal states without
  discretization). Sec. II.E ("Bogolubov coefficients and the Unruh effect", eq. 2.104) gives the 3+1
  coefficients; Sec. II.F is "Completeness of the Rindler modes".
* J. J. Bisognano, E. H. Wichmann, "On the duality condition for a Hermitian scalar field", J. Math. Phys. 16,
  985-1007 (1975), doi:10.1063/1.522605; and "On the duality condition for quantum fields", J. Math. Phys. 17,
  303-321 (1976), doi:10.1063/1.522898. New keys `bisognano1975`, `bisognano1976`. Used only as the cited
  general statement (vacuum restricted to the wedge algebra is KMS for boosts); not formalized.
* R. Haag, N. M. Hugenholtz, M. Winnink, "On the equilibrium states in quantum statistical mechanics",
  Commun. Math. Phys. 5, 215-236 (1967), doi:10.1007/BF01646342. Already `haag1967`. KMS as the definition of
  equilibrium, motivated by finite-volume Gibbs states.
* R. Haag, Local Quantum Physics, 2nd ed., Springer (1996), doi:10.1007/978-3-642-61458-3; Chapter V
  "Thermal States and Modular Automorphisms", pp. 199-270, doi:10.1007/978-3-642-61458-3_5. New key `haag1996`.
* N. D. Birrell, P. C. W. Davies, Quantum Fields in Curved Space, CUP (1982), doi:10.1017/CBO9780511622632.
  Already `birrell1982`. Mode expansion of the free field and the massless Wightman function.
* R. Kubo (1957) and P. C. Martin, J. Schwinger (1959) stay on the `kms-boundary-condition` box as they are.

I did not verify equation numbers in Birrell and Davies or section numbers inside Haag's Chapter V, so the
plan cites only the chapter. The finite-dimensional uniqueness proof in M2 is our own short argument through
the matrix centre; I did not find a verifiable published statement of exactly that lemma, so it is presented as
proved here, with HHW 1967 and Haag 1996 cited for the KMS criterion itself.

## 5. Milestones

Each is one new file under lean/FromAxioms, compiled once with `leanc.sh --olean` after the whole file is
written (batch fixes; the compile queue is shared). None edits an existing module, so nothing downstream
recompiles until the final docstring batch (end of M6), which recompiles everything importing Unruh and
Thermal (Thermal, ModeCount, GravityLinks, ...): schedule it when the queue is short. Units `ħ = c = 1` in M1
and M5; the joins to `Unruh` use `c = 1` instances (`vacuumOnWorldline 1 a`, `inertial 1`, `thermal 1 β`).

### M1a `FromAxioms/TwoPointIntegrals.lean` (3 h). Imports Mathlib only.

```lean
namespace FromAxioms.TwoPoint
open Complex MeasureTheory Set

/-- `∫_a^∞ e^{-z w} dw = e^{-z a}/z`. From `integral_exp_mul_complex_Ioi` with `a := -z`. -/
theorem integral_exp_neg_Ioi (z : ℂ) (hz : 0 < z.re) (a : ℝ) :
    ∫ w in Ioi a, cexp (-(z * w)) = cexp (-(z * a)) / z

/-- `∫_0^∞ w e^{-z w} dw = 1/z²`. Antiderivative `-(w/z + 1/z²) e^{-zw}`. -/
theorem integral_mul_exp_neg_Ioi (z : ℂ) (hz : 0 < z.re) :
    ∫ w in Ioi (0 : ℝ), (w : ℂ) * cexp (-(z * w)) = 1 / z ^ 2

/-- The transverse radial integral. `ρ e^{-z w}/w` with `w = √(q²+ρ²)` is the derivative of `-e^{-zw}/z`. -/
theorem integral_radial (z : ℂ) (hz : 0 < z.re) (q : ℝ) :
    ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * cexp (-(z * √(q ^ 2 + ρ ^ 2))) / √(q ^ 2 + ρ ^ 2)
      = cexp (-(z * |q|)) / z

/-- The longitudinal integral: two exponentials. -/
theorem integral_line (z : ℂ) (hz : 0 < z.re) (r : ℝ) :
    ∫ q : ℝ, cexp (-(z * |q|)) * cexp (I * q * r) = 2 * z / (z ^ 2 + r ^ 2)

theorem sq_add_sq_ne_zero (z : ℂ) (hz : 0 < z.re) (r : ℝ) : z ^ 2 + (r : ℂ) ^ 2 ≠ 0
```
Plus the integrability lemmas these need (`IntegrableOn` of each integrand, and the norm versions at real `z`
that M1b and M5 use for Fubini and for `integral_tsum`). Witness: the hypotheses are `0 < z.re` only; `z = 1`.

### M1b `FromAxioms/TwoPoint.lean` (6-7 h). Imports M1a, Unruh, Horizon, QuantumField.

```lean
abbrev Transverse := EuclideanSpace ℝ (Fin 2)
/-- `|k|` for `k = (q, k⊥)`. -/
noncomputable def freq (p : ℝ × Transverse) : ℝ := √(p.1 ^ 2 + ‖p.2‖ ^ 2)

/-- The vacuum mode integral of a massless field, `z = i s`, separation `r` along the first axis. -/
noncomputable def modeIntegral (z : ℂ) (r : ℝ) : ℂ :=
  1 / (2 * (2 * π) ^ 3) * ∫ p : ℝ × Transverse, cexp (-(z * freq p)) * cexp (I * p.1 * r) / freq p

theorem transverse_integral (z : ℂ) (hz : 0 < z.re) (q : ℝ) :
    ∫ k : Transverse, cexp (-(z * √(q ^ 2 + ‖k‖ ^ 2))) / √(q ^ 2 + ‖k‖ ^ 2)
      = 2 * π * cexp (-(z * |q|)) / z
  -- integral_fun_norm_addHaar (nsmul, ENNReal conversion of volume_ball_fin_two), then integral_radial
theorem modeIntegral_integrable (z : ℂ) (hz : 0 < z.re) (r : ℝ) : Integrable (fun p => ...)
  -- integrable_prod_iff; inner by integrable_fun_norm_addHaar, outer by the norm version of transverse_integral
theorem modeIntegral_eq (z : ℂ) (hz : 0 < z.re) (r : ℝ) :
    modeIntegral z r = 1 / (4 * π ^ 2 * (z ^ 2 + r ^ 2))      -- integral_prod, then integral_line

/-- The closed form, used for the images in M5. -/
noncomputable def wightman (s : ℂ) (r : ℝ) : ℂ := 1 / (4 * π ^ 2 * (r ^ 2 - s ^ 2))
theorem modeIntegral_eq_wightman (s : ℂ) (hs : s.im < 0) (r : ℝ) :
    modeIntegral (I * s) r = wightman s r
theorem wightman_at_rest (s : ℂ) : wightman s 0 = Unruh.inertial 1 s

/-- **Fact 1.** With `s = t - iε` and `ε → 0⁺`, the function is `1/(4π²(r² - t²))` off the light cone. -/
theorem modeIntegral_tendsto (t r : ℝ) (h : r ^ 2 ≠ t ^ 2) :
    Filter.Tendsto (fun ε : ℝ => modeIntegral (I * (t - ε * I)) r) (nhdsWithin 0 (Ioi 0))
      (nhds (((1 / (4 * π ^ 2 * (r ^ 2 - t ^ 2)) : ℝ) : ℂ)))

/-- **Fact 1 on the accelerated worldline**, at real separations. Exchanging `τ` and `τ'` gives the other
operator order, the function at `-(τ - τ')`. -/
theorem modeIntegral_on_worldline (a τ τ' : ℝ) (ha : a ≠ 0) (hτ : τ ≠ τ') :
    Filter.Tendsto
      (fun ε : ℝ => modeIntegral (I * ((Horizon.obsT 1 a τ - Horizon.obsT 1 a τ' : ℝ) - ε * I))
        (Horizon.obsX 1 a τ - Horizon.obsX 1 a τ'))
      (nhdsWithin 0 (Ioi 0)) (nhds (Unruh.vacuumOnWorldline 1 a ((τ - τ' : ℝ) : ℂ)))
  -- Unruh.interval_neg gives r² ≠ t²; Unruh.interval_eq, Unruh.vacuumOnWorldline_eq_interval

/-- The finite-mode form in the polynomial Fock model: `⟨0|φ(x)φ(y)|0⟩ = Σ_k u_k(x) conj(u_k(y))`. -/
noncomputable def fieldOp {M : Type*} [Fintype M] (u : M → ℂ) : Module.End ℂ (QuantumField.Fock M) :=
  ∑ k, (u k • QuantumField.fockLower k + (starRingEnd ℂ (u k)) • QuantumField.fockRaise k)
theorem fock_two_point {M : Type*} [Fintype M] [DecidableEq M] (u v : M → ℂ) :
    MvPolynomial.constantCoeff ((fieldOp u * fieldOp v) 1) = ∑ k, u k * starRingEnd ℂ (v k)
  -- written through QuantumField.fock_commutator and fockLower_one (the map arrow fock-creation-annihilation>vacuum-two-point
  -- needs this call path)
```
Witnesses: `modeIntegral_eq` at `z = 1`; `modeIntegral_on_worldline` at `a = 1, τ = 1, τ' = 0`;
`fock_two_point` at `M = Unit`, `u = v = 1`.

### M2 `FromAxioms/KMSGibbs.lean` (3 h). Imports Thermal, QuantumField.

```lean
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- KMS at shift `b` (= `ħ/(kT)`) for the evolution with levels `E`, at time 0 (all times then follow). -/
def IsKMS (E : I → ℝ) (ℏ b : ℝ) (ρ : Matrix I I ℂ) : Prop :=
  ∀ X Y : Matrix I I ℂ,
    (ρ * Thermal.evolve E ℏ (-((b : ℂ) * Complex.I)) X * Y).trace = (ρ * Y * X).trace

theorem gibbs_isKMS (E : I → ℝ) {k T ℏ : ℝ} (hk : 0 < k) (hT : 0 < T) (hℏ : 0 < ℏ) :
    IsKMS E ℏ (ℏ / (k * T)) (Thermal.density E k T)      -- Thermal.kms_boundary at z = 0

/-- **A KMS state of a finite system is the Gibbs state.** `σ = ρ e^{bH/ℏ}` commutes with every `X`
(from KMS for all `Y`), so it is scalar by `Matrix.mem_range_scalar_of_commute_single`. -/
theorem kms_unique (E : I → ℝ) {k T ℏ : ℝ} (hk : 0 < k) (hT : 0 < T) (hℏ : 0 < ℏ)
    (ρ : Matrix I I ℂ) (htr : ρ.trace = 1) (h : IsKMS E ℏ (ℏ / (k * T)) ρ) :
    ρ = Thermal.density E k T

/-- **The period fixes the temperature.** With two different levels, the Gibbs state at `T` is KMS at shift
`ħ/(kT')` only for `T' = T`. This is the finite-system reason to read a period as a temperature, the reading
in the definition `Unruh.kmsTemperature`. -/
theorem kms_period_fixes_temperature (E : I → ℝ) (i j : I) (hij : E i ≠ E j) {k T T' ℏ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hT' : 0 < T') (hℏ : 0 < ℏ) :
    IsKMS E ℏ (ℏ / (k * T')) (Thermal.density E k T) ↔ T' = T

/-- One mode in a stationary state with mean number `N`: `⟨q(s) q(0)⟩`. -/
noncomputable def modeTwoPoint (N ω : ℝ) (s : ℂ) : ℂ :=
  ((N + 1) * cexp (-(Complex.I * ω * s)) + N * cexp (Complex.I * ω * s)) / (2 * ω)

/-- The Gibbs weights of the mode give it, with `N` Planck's number. Uses `Thermal.mode_sums`. -/
theorem modeTwoPoint_of_gibbs (ω x : ℝ) (hx : 0 < x) (s : ℂ) :
    HasSum (fun n : ℕ => (Thermal.modeWeight x n : ℂ)
      * (((n + 1 : ℂ) * cexp (-(Complex.I * ω * s)) + n * cexp (Complex.I * ω * s)) / (2 * ω)))
      (modeTwoPoint (1 / (Real.exp x - 1)) ω s)

/-- Matrix elements in the number basis of one mode, in the polynomial Fock model: `⟨n| a a† |n⟩ = n + 1` and
`⟨n| a† a |n⟩ = n`. These are the weights of the two operator orders in `modeTwoPoint` and in M5's
`thermalSwapped`. -/
theorem number_basis_ladder (n : ℕ) :
    MvPolynomial.coeff (Finsupp.single () n)
        ((QuantumField.fockLower () * QuantumField.fockRaise ()) (MvPolynomial.X () ^ n)) = n + 1 ∧
    MvPolynomial.coeff (Finsupp.single () n)
        ((QuantumField.fockRaise () * QuantumField.fockLower ()) (MvPolynomial.X () ^ n)) = n

/-- **KMS for one mode is Planck's law.** -/
theorem mode_kms_iff_planck (N ω β : ℝ) (hω : 0 < ω) (hβ : 0 < β) :
    (∀ s : ℂ, modeTwoPoint N ω (s - β * Complex.I) = modeTwoPoint N ω (-s))
      ↔ N = 1 / (Real.exp (β * ω) - 1)
```
Witnesses: `gibbs_isKMS` is itself the witness for `kms_unique`'s hypothesis (`I = Fin 2`, any `E`,
`k = T = ℏ = 1`); `mode_kms_iff_planck` at `N = 1/(e - 1)`, `ω = β = 1`; `kms_period_fixes_temperature` at
`E = ![0, 1]`.

### M3 `FromAxioms/PositiveFrequency.lean` (5-6 h). Imports Unruh.

```lean
/-- Mathlib's Gamma integral for complex `r` with `0 < r.re`, by continuation from real `r`
(identity theorem on the right half-plane; template `integral_gaussian_complex`; differentiability of the
parametric integral by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_complex {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-(r * t)) = (1 / r) ^ a * Complex.Gamma a

/-- The positive-frequency superposition with damping `ε`: waves `e^{-iΩU}`, `Ω > 0`, with weight `Ω^{-iμ}`. -/
noncomputable def posFreqWave (μ ε U : ℝ) : ℂ :=
  ∫ Ω : ℝ in Ioi 0, (Ω : ℂ) ^ (-(Complex.I * μ)) * cexp (-((ε : ℂ) * Ω)) * cexp (-(Complex.I * Ω * U))

/-- It is the `U`-derivative of Unruh's mode, up to the constant `Γ(1 - iμ)`. -/
theorem posFreqWave_eq (μ ε U : ℝ) (hε : 0 < ε) :
    posFreqWave μ ε U = Complex.Gamma (1 - Complex.I * μ) * ((ε : ℂ) + Complex.I * U) ^ (Complex.I * μ - 1)

/-- The boundary value as the damping is removed: the mode on each side of `U = 0`. -/
noncomputable def boundaryWave (μ U : ℝ) : ℂ := limUnder (nhdsWithin 0 (Ioi 0)) (fun ε => posFreqWave μ ε U)

theorem posFreqWave_tendsto (μ U : ℝ) (hU : U ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => posFreqWave μ ε U) (nhdsWithin 0 (Ioi 0)) (nhds (boundaryWave μ U))

/-- **The far wedge is smaller by `e^{-πμ}`.** Stated about the boundary values of the positive-frequency
integral; the principal branch appears only inside the proof (`posFreqWave_eq` and the limit). -/
theorem boundary_ratio (μ U : ℝ) (hU : 0 < U) :
    ‖boundaryWave μ U‖ = Real.exp (-(π * μ)) * ‖boundaryWave μ (-U)‖

/-- The mirror superposition, of negative frequencies `e^{+iΩU}`, is the continuation through the upper half
plane. (That no nonzero function is both kinds is not proved here and is not used.) -/
theorem mirror_is_negative_frequency (μ ε U : ℝ) (hε : 0 < ε) :
    ∫ Ω : ℝ in Ioi 0, (Ω : ℂ) ^ (-(Complex.I * μ)) * cexp (-((ε : ℂ) * Ω)) * cexp (Complex.I * Ω * U)
      = Complex.Gamma (1 - Complex.I * μ) * ((ε : ℂ) - Complex.I * U) ^ (Complex.I * μ - 1)

/-- **The ratio of `Unruh.unruh_mode_ratio`, from positive frequency.** With `μ = cω/a` and `U` the light-cone
coordinate of `Unruh.null_coordinate` (observer's side `U < 0`), the squared far/near ratio is `e^{-2πcω/a}`.
The far side is the side `unruh_mode_ratio` makes smaller. -/
theorem mode_ratio_from_positive_frequency (c a ω N U : ℝ) (hU : 0 < U) :
    (N * ‖boundaryWave (c * ω / a) U‖) ^ 2
      = Real.exp (-(2 * π * (c * ω) / a)) * (N * ‖boundaryWave (c * ω / a) (-U)‖) ^ 2
```
Note: the derivative mode is used because `Ω^{-iμ-1}` is not integrable at 0; the size ratio of a mode and of its
`U`-derivative across `U = 0` is the same (`|U|^{-1}` is even). The common factor `Γ(1 - iμ)` cancels in the ratio.
Witness: `ε = 1`, `U = 1`, `μ = 1` (numerically checked by the skeptic at `μ = 0.7`, `ε = 0.3`, `U = 1.3`).
Sign conventions (positive frequency `e^{-iΩt}`, right wedge `U < 0`, `null_coordinate`'s `x = -aU/c`) are the
mirror image of Crispino's `V` sector; check before writing.

### M4 `FromAxioms/PairVacuum.lean` (4 h). Imports ModeCount, Thermal, M3.

States of one pair of Rindler modes, `R` (observer's wedge) and `L`, as coefficient functions in the basis
`X_R^n X_L^m` (the same convention as `QuantumField.Fock`: lowering is the derivative, norm weight `n! m!`).
Infinite sums are needed because the squeezed state is not a polynomial.

```lean
abbrev PairState := ℕ × ℕ → ℂ
def lowerR (ψ : PairState) : PairState := fun p => (p.1 + 1) * ψ (p.1 + 1, p.2)
def raiseL (ψ : PairState) : PairState := fun p => if p.2 = 0 then 0 else ψ (p.1, p.2 - 1)
-- lowerL, raiseR symmetric
theorem lower_raise_agree_with_fock : on finitely supported ψ these are `QuantumField.fockLower`,
  `fockRaise` on `Fock (Fin 2)` (via `MvPolynomial.coeff`)

/-- **Named hypothesis.** The state is the joint vacuum of Unruh's two operators for this frequency
(Crispino, Higuchi and Matsas 2008, eqs. 2.66-2.67). -/
def PairVacuum (α β : ℝ) (ψ : PairState) : Prop :=
  (fun p => α * lowerR ψ p - β * raiseL ψ p) = 0 ∧ (fun p => α * lowerL ψ p - β * raiseR ψ p) = 0

/-- The recursion of eq. 2.75 and its solution, eq. 2.76. -/
theorem pairVacuum_iff (α β : ℝ) (hα : 0 < α) (ψ : PairState) :
    PairVacuum α β ψ ↔ ∀ n m, ψ (n, m) = if n = m then (β / α) ^ n / n.factorial * ψ (0, 0) else 0

noncomputable def squeezed (t : ℝ) : PairState :=
  fun p => if p.1 = p.2 then (t : ℂ) ^ p.1 / p.1.factorial else 0
theorem squeezed_pairVacuum (α β : ℝ) (hα : 0 < α) : PairVacuum α β (squeezed (β / α))   -- witness

/-- Diagonal of the reduced state on `R`; the off-diagonal part vanishes (`reduced_offdiag`). -/
noncomputable def reducedWeight (ψ : PairState) (n : ℕ) : ℝ :=
  ∑' m, ‖ψ (n, m)‖ ^ 2 * n.factorial * m.factorial

/-- **The observer's mode is in a Gibbs state** (eq. 2.78). Only `0 < β < α` is used. -/
theorem reduced_is_gibbs (α β : ℝ) (hβ : 0 < β) (hlt : β < α)
    (ψ : PairState) (h : PairVacuum α β ψ) (h0 : ψ (0, 0) ≠ 0) (n : ℕ) :
    reducedWeight ψ n / ∑' m, reducedWeight ψ m = Thermal.modeWeight (-Real.log ((β / α) ^ 2)) n

/-- The mean is `β²`, as `ModeCount.vacuum_count` finds from the polynomial model. This is the one place the
normalization is used: without it the mean is `t²/(1 - t²)`, `t = β/α`. -/
theorem reduced_mean (α β : ℝ) (hβ : 0 < β) (hlt : β < α) (hn : α ^ 2 - β ^ 2 = 1)
    (ψ : PairState) (h : PairVacuum α β ψ) (h0 : ψ (0, 0) ≠ 0) :
    HasSum (fun n : ℕ => (n : ℝ) * (reducedWeight ψ n / ∑' m, reducedWeight ψ m)) (β ^ 2)

/-- `α² - β² = 1` is exactly the oscillator commutator. Converse of `ModeCount.canonical`; the computation
`[b, b†] = (α² - β²) • 1` holds for all `i j`, including `i = j`. Proof through `ModeCount.canonical` and
`QuantumField.fock_commutator` (the map arrow fock-creation-annihilation>unruh-modes needs this call path). -/
theorem canonical_iff {M : Type*} [DecidableEq M] (i j : M) (α β : ℝ) :
    ModeCount.lower i j α β * ModeCount.raise i j α β - ModeCount.raise i j α β * ModeCount.lower i j α β = 1
      ↔ α ^ 2 - β ^ 2 = 1

/-- **At the Unruh temperature.** With `β/α = e^{-πcω/a}` (M3), the weights are Gibbs at
`T = Unruh.kmsTemperature ℏ k (2πc/a)` for the level spacing `ħω`. `β < α` follows from `hr`. -/
theorem pair_vacuum_at_unruh (ℏ c k a ω : ℝ) (hℏ : 0 < ℏ) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hω : 0 < ω)
    (α β : ℝ) (hα : 0 < α) (hr : β = Real.exp (-(π * (c * ω / a))) * α)
    (ψ : PairState) (h : PairVacuum α β ψ) (h0 : ψ (0, 0) ≠ 0) (n : ℕ) :
    reducedWeight ψ n / ∑' m, reducedWeight ψ m
      = Thermal.modeWeight (ℏ * ω / (k * Unruh.kmsTemperature ℏ k (2 * π * c / a))) n
```
Witness: `α = cosh r`, `β = sinh r` with `r > 0` (or `Unruh.bogoliubov_exists`), `ψ = squeezed (β/α)`. The hypothesis
`hr` is fed by M3's `boundary_ratio` in M6, so the principal branch enters only inside M3's proofs.

### M5 `FromAxioms/ThermalModes.lean` (5-6 h). Imports M1b, M2, Unruh.

```lean
noncomputable def planck (β ω : ℝ) : ℝ := 1 / (Real.exp (β * ω) - 1)

/-- The two-point function of the field at rest in a bath: Planck's number in every mode,
`⟨φ(x)φ(y)⟩` with `s = t_x - t_y`, `r = x₁ - y₁`. Converges for `-β < Im s < 0`. -/
noncomputable def thermalTwoPoint (β : ℝ) (s : ℂ) (r : ℝ) : ℂ :=
  1 / (2 * π) ^ 3 * ∫ p : ℝ × Transverse,
    KMSGibbs.modeTwoPoint (planck β (freq p)) (freq p) s * cexp (Complex.I * p.1 * r)

/-- The other operator order, `⟨φ(y)φ(x)⟩`, written from the operator order: `n + 1` multiplies
`u_k(y) conj(u_k(x))` and `n` multiplies `conj(u_k(y)) u_k(x)` (`KMSGibbs.number_basis_ladder`).
Converges for `0 < Im s < β`. -/
noncomputable def thermalSwapped (β : ℝ) (s : ℂ) (r : ℝ) : ℂ :=
  1 / (2 * π) ^ 3 * ∫ p : ℝ × Transverse,
    ((1 + planck β (freq p)) * cexp (Complex.I * freq p * s) * cexp (-(Complex.I * p.1 * r))
      + planck β (freq p) * cexp (-(Complex.I * freq p * s)) * cexp (Complex.I * p.1 * r)) / (2 * freq p)

theorem thermalTwoPoint_integrable (β : ℝ) (hβ : 0 < β) (s : ℂ) (h1 : -β < s.im) (h2 : s.im < 0) (r : ℝ) :
    Integrable (fun p : ℝ × Transverse => ...)

/-- **The bath is a sum of images of the vacuum.** -/
theorem thermalTwoPoint_eq_images (β : ℝ) (hβ : 0 < β) (s : ℂ) (h1 : -β < s.im) (h2 : s.im < 0) (r : ℝ) :
    HasSum (fun m : ℤ => wightman (s - m * β * Complex.I) r) (thermalTwoPoint β s r)
  -- geometric expansion of planck, MeasureTheory.integral_tsum, modeIntegral_eq with z = mβ ± i s

theorem thermalTwoPoint_at_rest (β : ℝ) (hβ : 0 < β) (s : ℂ) (h1 : -β < s.im) (h2 : s.im < 0)
    (h3 : 0 < s.re) : thermalTwoPoint β s 0 = Unruh.thermal 1 β s
  -- wightman_at_rest, Unruh.hasSum_images

/-- **The worldline function is the function of an inertial detector in a Planck bath at `T = a/2π`.**
A statement about functions (the known 3+1 massless coincidence), not about states. -/
theorem vacuum_on_worldline_is_bath (a : ℝ) (ha : 0 < a) (s : ℂ) (h1 : -(2 * π / a) < s.im) (h2 : s.im < 0)
    (h3 : 0 < s.re) : Unruh.vacuumOnWorldline 1 a s = thermalTwoPoint (2 * π / a) s 0
  -- Unruh.vacuumOnWorldline_eq_thermal, thermalTwoPoint_at_rest

/-- Shift back by `iβ`. Pointwise from `KMSGibbs.mode_kms_iff_planck` at `ω = freq p > 0`; at `p = 0` both
integrands are `0`. No strip hypothesis is used: both sides are the same integral. -/
theorem thermal_kms (β : ℝ) (hβ : 0 < β) (s : ℂ) (r : ℝ) :
    thermalTwoPoint β (s - β * Complex.I) r = thermalTwoPoint β (-s) r

/-- **Swapping the two insertions is `s ↦ -s`.** At `r = 0` the integrands agree pointwise; at general `r`, split
into two integrable terms and flip `p.1 ↦ -p.1` in one (`freq` is even in `p.1`). -/
theorem thermalSwapped_eq (β : ℝ) (hβ : 0 < β) (s : ℂ) (h1 : 0 < s.im) (h2 : s.im < β) (r : ℝ) :
    thermalSwapped β s r = thermalTwoPoint β (-s) r

/-- **The KMS relation of the bath, with the operator order swapped.** -/
theorem thermal_kms_swapped (β : ℝ) (hβ : 0 < β) (s : ℂ) (h1 : 0 < s.im) (h2 : s.im < β) (r : ℝ) :
    thermalTwoPoint β (s - β * Complex.I) r = thermalSwapped β s r
```
Witness: `β = 1`, `s = 1 - I/2` (images; numerically checked by the skeptic at `s = 0.5 - 0.3i`, `r = 0.4`),
`s = 1 + I/2` (swap). The swap of sum and integral needs `Σ_m ∫‖term_m‖ < ∞`; each `∫‖term_m‖` is
`modeIntegral_eq` at real `z = mβ ∓ Im s`, `r = 0`, so it is `1/(4π² z²)`, summable. `integral_tsum` needs a.e.
strong measurability of each term on two `ℕ`-indexed families and a.e. `freq p > 0`. Extending
`thermalTwoPoint_at_rest` from `0 < s.re` to the whole strip is optional (generalize `Unruh.sum_inv_sq` to `z ∉ ℤ`).

### M6 `FromAxioms/HorizonFields.lean` (2 h). Imports M1b, M2, M3, M4, M5, Thermal.

```lean
/-- **Fact 1.** At real, off-coincidence separations the vacuum mode integral along the accelerated worldline
is `Unruh.vacuumOnWorldline 1 a (τ - τ')`; exchanging `τ, τ'` gives the other order, its value at `-(τ - τ')`.
The complex-`s` function used by `vacuumOnWorldline_periodic`, `_kms` and `_eq_thermal` is its meromorphic
continuation (unique by the identity theorem; not a separate statement here). -/
theorem fact_one (a τ τ' : ℝ) (ha : a ≠ 0) (hτ : τ ≠ τ') : <statement of TwoPoint.modeIntegral_on_worldline>

/-- **Fact 2.** The worldline function, shifted back by `iβ` with `β = 2π/a`, is the swapped-order correlator of
the inertial Planck bath at `T = a/2π`, whose function it equals (`vacuum_on_worldline_is_bath`). So
`Thermal.unruh_kms_relation` is the KMS relation of that bath, order swap included. `KMSGibbs.kms_unique`
is the finite-system reason to read the period as a temperature; `Unruh.kmsTemperature` stays a definition. -/
theorem fact_two (a : ℝ) (ha : 0 < a) (s : ℂ) (h1 : 0 < s.im) (h2 : s.im < 2 * π / a) (h3 : 0 < s.re) :
    Unruh.vacuumOnWorldline 1 a (s - ((2 * π / a : ℝ) : ℂ) * Complex.I)
      = ThermalModes.thermalSwapped (2 * π / a) s 0
  -- vacuum_on_worldline_is_bath at s - iβ (Im in (-β, 0), Re = s.re > 0), then thermal_kms_swapped
  -- (whose proof goes through KMSGibbs.mode_kms_iff_planck: the arrow thermal-period>horizon-temperature)

/-- **Fact 3.** With `α`, `β` the sizes of the positive-frequency mode on the near and far side, and the pair
in Unruh's vacuum, the observer's mode is Gibbs at Unruh's temperature with mean `β²`. -/
theorem fact_three (ℏ c k a ω N U : ℝ) (hℏ : 0 < ℏ) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hω : 0 < ω)
    (hN : 0 < N) (hU : 0 < U) (ψ : PairVacuum.PairState)
    (h : PairVacuum.PairVacuum (N * ‖boundaryWave (c * ω / a) (-U)‖) (N * ‖boundaryWave (c * ω / a) U‖) ψ)
    (h0 : ψ (0, 0) ≠ 0) (n : ℕ) :
    reducedWeight ψ n / ∑' m, reducedWeight ψ m
      = Thermal.modeWeight (ℏ * ω / (k * Unruh.kmsTemperature ℏ k (2 * π * c / a))) n
  -- boundary_ratio gives hr; pair_vacuum_at_unruh. Needs ‖boundaryWave μ (-U)‖ ≠ 0 (Gamma_ne_zero, cpow ≠ 0).

theorem horizon_fields_can_hold (c a ω : ℝ) (hc : 0 < c) (ha : 0 < a) (hω : 0 < ω) :
    ∃ α β ψ, 0 < α ∧ α ^ 2 - β ^ 2 = 1 ∧ β = Real.exp (-(π * (c * ω / a))) * α
      ∧ PairVacuum.PairVacuum α β ψ ∧ ψ (0, 0) ≠ 0       -- witness: squeezed, α = 1/√(1 - t²)
```
Optional M6b (2 h): `worldline_continuation_unique`: an analytic function on `ℂ` minus the poles
`2πin/a` that agrees with the field values at real `s ≠ 0` is `vacuumOnWorldline 1 a`
(`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`; the complement of a countable set in `ℂ` is
connected). Do it only if a reviewer asks; the box text states the scope either way.

At the end of M6, batch the docstring edits (Unruh.lean "What is taken as given", `Unruh.thermal`,
`Unruh.kmsTemperature`, the `Thermal.unruh_kms_relation` and `unruh_kms_period` caveats) into one recompile,
scheduled when the queue is short (it rebuilds Thermal, ModeCount, GravityLinks and the rest downstream).
The ModeCount header is left to its session.

Total about 30-35 hours (M1a 3, M1b 6-7, M2 3, M3 5-6, M4 4, M5 5-6, M6 2, map and docs 1-2).

## 6. Named hypotheses after the plan

* `PairVacuum α β ψ` (M4, a Prop def): for each Unruh frequency the state is annihilated by
  `α b_R - β b_L†` and `α b_L - β b_R†`. Source: Unruh 1976; Crispino, Higuchi and Matsas 2008, eqs. 2.66-2.67
  (eq. 2.75-2.76 is its solution, which M4 proves). It is no stronger than the source, which asserts exactly this.
  The steps behind it that stay unproved, all to be listed in the box x text:
  1. a field operator smeared with a positive-frequency function annihilates the continuum vacuum (M3 proves
     the boundary functions are positive frequency, nothing about operators);
  2. the operator of the mode function `G = g_R + e^{-πω/a} conj(g_L)` is `a_R - e^{-πω/a} a_L†`, through the
     Klein-Gordon inner product (Crispino eqs. 2.61-2.65);
  3. the far-side piece is the conjugate of the left-wedge mode, which is why `b_L†` (not `b_L`) appears;
  4. continuum modes are replaced by discrete frequencies `ω_i` (Crispino footnote 13; continuous form eq. 2.72);
  5. completeness of the Rindler modes (Crispino Sec. II.F), which lets the field split into independent pairs.
  The general algebraic statement is Bisognano and Wichmann 1975, 1976; it is cited, not used.
* Not a hypothesis but stated in the box text: the continuum field's two-point function is defined as its mode
  integral. `fock_two_point` proves the finite-mode sum. An optional M1c (3 h) would prove the box sums
  `Σ_{k ∈ (2π/L)ℤ³} L^{-3} f(k)` converge to the integral for the M1b integrand with `Re z > 0`; recommend
  doing it only if a reviewer asks, since it adds no physics.
* `α² - β² = 1` is needed only to write the mean as `β²` (`reduced_mean`); the Gibbs weights need only
  `0 < β < α`, and `canonical_iff` identifies the normalization with `[b, b†] = 1`.
* Reading a KMS period as a temperature: proved for finite systems (M2, `kms_unique`) and for the Planck modes of
  the field (M2 `mode_kms_iff_planck`, M5). `Unruh.kmsTemperature` stays a definition.
* Scope of fact 1 at complex `s`: by meromorphic continuation (section 3), a remark unless M6b is done.

## 7. Risks

1. M3's complex-`r` Gamma integral is not in Mathlib (only real `r`, Gamma/Basic.lean:372). The continuation needs
   differentiability in `r` of a parametric integral and the identity theorem. Budget 5-6 h; fallback is the ODE
   `F'(r) = -(a/r) F(r)` with uniqueness on the half-plane, which needs the same differentiation under the
   integral sign. `posFreqWave_tendsto` needs continuity of `cpow` at `iU` off the branch cut, true for `U ≠ 0`.
2. M1b on `ℝ × EuclideanSpace ℝ (Fin 2)`: Fubini, the `nsmul` and ENNReal conversions of
   `integral_fun_norm_addHaar` and `volume_ball_fin_two`, norm integrability, two limits, the worldline join and the
   Fock lemma. Budgeted 6-7 h. Fallback: polar coordinates on `ℝ × ℝ` via `integral_comp_polarCoord_symm`.
3. Fact 3 is proved for the dependence on `U` (the 1+1 or zero transverse momentum sector). The 3+1 Rindler
   modes with `k⊥ ≠ 0` are Bessel functions (Crispino Sec. II.E, eq. 2.104) with the same ratio; not formalized.
   Facts 1 and 2 are genuinely 3+1. The box text must say this.
4. Sign conventions: `iε` direction in `s = t - iε`, which wedge is near, the sign of `β` (Crispino eq. 2.60 has
   `β^L = -e^{-πω/a} α^{R*}`), and the mirror between Crispino's `V` sector and the `U` sector here. Weights depend on
   `t²` only, but the positive-frequency side does not; check before writing M3.
5. M4 imports ModeCount, which is untracked. It must be committed by its session first, or M4 waits.
6. `Unruh.hasSum_images` requires `0 < s.re`; M5 and `fact_two` are stated there. Evenness covers `s.re < 0`;
   `s.re = 0` in the strip needs the generalized `sum_inv_sq` (optional).
7. M5's `integral_tsum` needs a.e. strong measurability of each term and the summable bound; the bound comes from
   M1b at real `z`, so M1b must also give the norm integral. `thermalSwapped_eq` at general `r` needs the
   reflection `p.1 ↦ -p.1` on the product measure (through `integral_prod` and `integral_neg_eq_self` on `ℝ`).
8. The map rows move (section 8): `horizon-temperature`, `kms-boundary-condition` and `thermal-boson-occupation` go down three to four rows into crowded
   rows 16-17. The geometry checks of check.js decide the columns; budget an hour.

## 8. Map and TODO changes when done

Mechanics: edit the box lists in map/data-*.js (patch entries in data-4.js if that is the convention then),
run `python3 map/tools/leanindex.py`, then `node map/tools/check.js --strict`, which regenerates map/formal.js
(never edit formal.js by hand). A `pr>pr` arrow needs a Lean call path from a theorem in the user box's lean list
to a theorem in the dependency's lean list. Every arrow must go down: the dependency's row `r` must be smaller.

* New box `vacuum-two-point` (k 'pr', r 14), "The vacuum two-point function of a massless field". eq
  `\langle\phi\phi\rangle=\frac{1}{4\pi^{2}(r^{2}-(t-i\epsilon)^{2})}`. lean: `TwoPoint:modeIntegral_eq`,
  `TwoPoint:modeIntegral_eq_wightman`, `TwoPoint:modeIntegral_tendsto`, `TwoPoint:modeIntegral_on_worldline`,
  `TwoPoint:wightman_at_rest`, `TwoPoint:fock_two_point`. src: birrell1982, crispino2008. d: ['fock-creation-annihilation']
  (path `fock_two_point` to `QuantumField:fock_commutator`). Not `free-lattice-field`: no theorem here uses one of its
  theorems. x: the continuum function is defined as the mode integral, the finite-mode sum is proved, values
  at real separations (scope of section 3).
* New box `thermal-period` (k 'pr', r 15), "A period in imaginary time is a temperature". lean:
  `KMSGibbs:gibbs_isKMS`, `KMSGibbs:kms_unique`, `KMSGibbs:kms_period_fixes_temperature`,
  `KMSGibbs:modeTwoPoint_of_gibbs`, `KMSGibbs:number_basis_ladder`, `KMSGibbs:mode_kms_iff_planck`,
  `ThermalModes:thermalTwoPoint_eq_images`, `ThermalModes:thermalTwoPoint_at_rest`,
  `ThermalModes:vacuum_on_worldline_is_bath`, `ThermalModes:thermal_kms`, `ThermalModes:thermalSwapped_eq`,
  `ThermalModes:thermal_kms_swapped`. src: haag1967, haag1996, kubo1957. d: ['gibbs-entropy-maximum', 'vacuum-two-point']
  (paths: `gibbs_isKMS` to `Thermal:kms_boundary` to `Thermal:density_state`; `thermalTwoPoint_eq_images` to
  `TwoPoint:modeIntegral_eq`). Not `thermal-boson-occupation` (it rests on `horizon-temperature`, so that would be a cycle), even
  though `modeTwoPoint_of_gibbs` uses `Thermal:mode_sums`. A new box, not the `kms-boundary-condition` box, because `kms-boundary-condition` rests on
  `horizon-temperature` and this must sit upstream of it.
* New box `unruh-modes` (k 'pr', r 14), "Positive frequency fixes the mixing, and the observer's mode is Gibbs".
  lean: the M3 theorems (`PositiveFrequency:posFreqWave_eq`, `posFreqWave_tendsto`, `boundary_ratio`,
  `mirror_is_negative_frequency`, `mode_ratio_from_positive_frequency`), `PairVacuum:pairVacuum_iff`,
  `PairVacuum:squeezed_pairVacuum`, `PairVacuum:reduced_is_gibbs`, `PairVacuum:reduced_mean`,
  `PairVacuum:canonical_iff`, `PairVacuum:pair_vacuum_at_unruh`, `ModeCount:vacuum_count`.
  src: unruh1976, crispino2008#Section II.C. d: ['given-horizon-thermometry', 'fock-creation-annihilation'] (premise; and the path
  `canonical_iff` to `ModeCount.canonical` to `QuantumField:fock_commutator`). No `gibbs-entropy-maximum` arrow: M4 uses
  `Thermal.modeWeight`/`mode_sums`, which sit on `thermal-boson-occupation`. g: the 1+1 (`U`-only) scope of risk 3.
* `given-horizon-thermometry` (stays r 11): keep the id (stable arrows), retitle "The vacuum of Unruh's modes", l
  `The vacuum of|Unruh's modes`, math `(\alpha b_R-\beta b_L^\dagger)|0\rangle=0`, src unruh1976,
  crispino2008#Section II.C, bisognano1975, bisognano1976 (kubo1957 and haag1967 stay cited on `kms-boundary-condition`,
  birrell1982 on `horizon-temperature`). x: the `PairVacuum` statement and the five unproved steps of section 6.
  lean: ['PairVacuum:PairVacuum', 'HorizonFields:horizon_fields_can_hold'].
* `horizon-temperature`: moves from r 12 to r 16 (its new dependencies sit at r 14 and 15). d becomes
  ['vacuum-two-point', 'thermal-period', 'unruh-modes', 'invariant-speed']; add `HorizonFields:fact_one`, `fact_two`,
  `fact_three` to lean (paths: `fact_one` to `modeIntegral_on_worldline`; `fact_two` through `thermal_kms_swapped`
  and `thermal_kms` to `KMSGibbs:mode_kms_iff_planck`; `fact_three` to `pair_vacuum_at_unruh`). Rewrite g: the ratio
  and the side are derived from positive frequency; `planck_from_bogoliubov` and `planck_at_unruh_temperature` keep
  the ratio as a hypothesis, `planck_at_unruh_from_modes` and `HorizonFields:fact_three` derive it.
* Forced row moves (computed from the d lists with the new arrows; nothing else moves): `kms-boundary-condition` 13 to 17,
  `thermal-boson-occupation` 14 to 17. Rows 16-17 are crowded (row 17 has einstein@10.4, jacobson@12.4,
  given-entropy-flux-bounds@13.8); pick columns, or put `kms-boundary-condition`/`thermal-boson-occupation` at r 18, until the geometry checks pass. New
  boxes need c values near 12 (r 14 has boson-mode@11.8 today, which moves out; r 15 has curvature@11.4,
  focusing@13).
* `kms-boundary-condition` box: replace "that reading is not proved here" with: the bath's swapped order is proved to be the
  function at `-s` (`ThermalModes:thermalSwapped_eq`), and the worldline function shifted by `iħ/(kT)` is that
  bath's swapped correlator (`HorizonFields:fact_two`); along the worldline itself, exchanging the two events
  gives the function at `-s` at real separations (`TwoPoint:modeIntegral_on_worldline`). Add
  `ThermalModes:thermal_kms_swapped` to its lean list.
* map/sources.js (hand-maintained; tools/mksources.py only writes info/lean-sources.json): add `bisognano1975`,
  `bisognano1976`, `haag1996` with fields a, t, v, y, u (https DOI links of section 4).
* Essay info/index.html line 1388, "Taken as given": replace "we assume the free massless vacuum correlator and
  the thermal interpretation of its boundary values ..." with: the correlator, the KMS reading and the mode ratio
  are proved; the remaining input is that the vacuum is the joint vacuum of Unruh's mode operators (with the
  five steps behind it), for modes depending on one light-cone coordinate. In the same paragraph, "rests on the
  three facts about fields near a horizon above" becomes "rests on the input about Unruh's modes above". Line 1404:
  "from three cited facts about fields" becomes "from one cited input about Unruh's modes", and "the three facts
  about fields near a horizon that make the horizon warm" becomes "the input about Unruh's modes that makes the
  horizon warm".
* lean/FromAxioms.lean: add the seven modules (TwoPointIntegrals, TwoPoint, KMSGibbs, PositiveFrequency,
  PairVacuum, ThermalModes, HorizonFields) and their rows in the module table.

TODO.md (committed version, HEAD f8c6233, section "Horizon fields and thermodynamics", lines 364-376):

* Delete the four items "The vacuum two-point function of a massless free field ...", "A mixing of wave modes
  with Bogoliubov coefficients ...", "The KMS condition for the field state ..." and "`given-horizon-thermometry`. The
  vacuum two-point function is the massless-field item above ...". (The older audit items B8-1 on `horizon-temperature`
  and B8-3 on the `unruh_kms_period` docstring were already deleted in f8c6233; the docstring edit at the end of
  M6 settles what B8-3 asked.)
* Item 5 of the ranked list (line 131) becomes: "`given-horizon-thermometry` (10), now only `PairVacuum`. Prove the five
  steps behind it: positive-frequency smearing annihilates the vacuum in a continuum Fock model, the operator of
  Unruh's mode function through the Klein-Gordon product, the conjugate far-side piece, the continuum limit of
  the discrete frequencies, and completeness of Unruh's modes (Crispino, Higuchi and Matsas 2008, Sec. II.F).
  Extend M3 to transverse momentum (Bessel modes, Sec. II.E)." Add the same as one item under "Horizon fields and
  thermodynamics".
* Line 83, "Plans being written": drop `given-horizon-thermometry` from that list once the plan is saved.
* Per "plans in lean/drafts": copy this plan to lean/drafts/plans/horizon-fields.md and list it in TODO with
  `main-next`, `vertex`, `einstein-equation-from-action`, `turns` (line 70 on) when the user approves.
* Add the optional M1c (box sums to the integral) and M6b (continuation uniqueness) only if asked.

## 9. Skeptic points not adopted, or adopted with changes

Every point was checked and all are adopted. Four were adopted with changes:

* KMS swap (point 3). The skeptic's `thermalSwapped` put `e^{ik₁r}` on both terms, which makes the swap a
  pointwise identity. I wrote `thermalSwapped` from the operator order instead (`e^{-ik₁r}` on the `n + 1` term),
  so that it is the swapped correlator by construction and not by choice of integrand. At `r = 0`, the only case
  `fact_two` uses, the two forms agree pointwise; at general `r`, `thermalSwapped_eq` needs one reflection
  `k₁ ↦ -k₁` (risk 7). I also state `thermal_kms` without the strip hypothesis, since the equality is of the same
  integral and the strip is not used; convergence is a separate theorem (`thermalTwoPoint_integrable`).
* Map mechanics (point 11). Adopted, and one more problem found: every arrow must go down in rows, and `fock-creation-annihilation`
  (r 13) and `gibbs-entropy-maximum` (r 12) sit below `horizon-temperature` (r 12). So the new boxes cannot feed `horizon-temperature` where it
  is. The plan now moves `horizon-temperature` to r 16 and `kms-boundary-condition`, `thermal-boson-occupation` to r 17 (computed; no other box moves).
  I also moved the `ThermalModes` theorems into `thermal-period` (d gibbs, vacuum-two-point) so that every arrow
  into `horizon-temperature` has a call path (`fact_two` reaches `KMSGibbs:mode_kms_iff_planck` through `thermal_kms`).
* TODO (point 12). The committed TODO moved to f8c6233 while this plan was written; the B8-3 item the skeptic
  named is already deleted there, and its successor "The KMS condition for the field state" (line 370) is the
  one this plan deletes. The essay lines are 1388 and 1404 in the current file.
* Crispino numbering (point 8). Adopted; I read the arXiv HTML myself, which numbers sections II.1 to II.9 and
  equations (60), (61), ... The journal numbering (Sec. II.C, eq. 2.60) is taken from the skeptic's Crossref check
  of the section titles, and the plan gives both so that either copy can be checked.
