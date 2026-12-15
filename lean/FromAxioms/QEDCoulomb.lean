import FromAxioms.QEDScattering
import FromAxioms.Scales

/-!
# Static photon exchange, the Coulomb force and the fine-structure constant

The three-dimensional kernel 1/|k|² has no absolutely convergent Fourier integral.
We transform it against arbitrary Schwartz functions instead. Gaussian integrals
represent the kernels on both sides, and absolute integrability of the pairings
justifies changing the order of integration. With Mathlib's Fourier convention
the physical wave vector k equals 2π times the frequency ξ.

The tree prescription identifies the static current contraction divided by the
vacuum permittivity with the Fourier kernel of the interaction energy. The
force is minus the derivative of that energy with respect to separation.

The final numerical bounds use the 2022 CODATA inputs in SI units. In the revised SI the
charge and Planck's constant are exact, and the CODATA value of ε₀ is computed from the
measured α. So the bounds on 1/α check the formula and the units, not α itself.
-/

namespace FromAxioms.QEDCoulomb

open Set MeasureTheory Real Metric FourierTransform
open scoped SchwartzMap RealInnerProductSpace
open FromAxioms.QEDScattering

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-! ## Integrability at the singularity and at infinity -/

/-- Multiplication by 1/|x| or 1/|x|² leaves a Schwartz test function integrable
in three dimensions. The value assigned at the origin is immaterial. -/
theorem inverse_power_integrable (φ : 𝓢(Space, ℂ)) (n : ℕ) (hn : n < 3) :
    Integrable (fun x => (‖x‖ ^ n)⁻¹ * ‖φ x‖) := by
  have hm : Measurable (fun x => (‖x‖ ^ n)⁻¹ * ‖φ x‖) :=
    (measurable_id.norm.pow_const n).inv.mul φ.continuous.measurable.norm
  have hi : IntegrableOn (fun x => (‖x‖ ^ n)⁻¹ * ‖φ x‖) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (by simp [Space]) (α := n)
      (C := SchwartzMap.seminorm ℝ 0 0 φ) ?_ ?_ hm.aestronglyMeasurable
    · simpa [Space] using hn
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℝ x) (by positivity)
  have ho : IntegrableOn (fun x => (‖x‖ ^ n)⁻¹ * ‖φ x‖) (ball 0 1)ᶜ := by
    refine (φ.integrable (μ := volume)).norm.integrableOn.mono'
      hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have h : 1 ≤ ‖x‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hx)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ h))
  simpa [integrableOn_univ] using hi.union ho

/-- Fubini for a nonnegative family of layers paired with a complex test function. -/
theorem pair_layers (φ : 𝓢(Space, ℂ)) (F : Space → ℝ) (H : ℝ → Space → ℝ)
    (hm : Measurable (Function.uncurry H))
    (hp : ∀ t > 0, ∀ x, 0 ≤ H t x)
    (hf : ∀ x ≠ 0, (∫ t in Ioi (0 : ℝ), H t x) = F x)
    (hn : ∀ x ≠ 0, F x ≠ 0)
    (hi : Integrable (fun x => F x * ‖φ x‖)) :
    (∫ x, F x • φ x) = ∫ t in Ioi (0 : ℝ), ∫ x, H t x • φ x := by
  have h0 : ∀ᵐ x : Space, x ≠ 0 := by simp [ae_iff]
  have hmeas : Measurable (Function.uncurry (fun t x => H t x • φ x)) :=
    hm.smul (φ.continuous.measurable.comp measurable_snd)
  have hprod : Integrable (Function.uncurry (fun t x => H t x • φ x))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [h0] with x hx
      have htx : IntegrableOn (fun t => H t x) (Ioi (0 : ℝ)) := by
        by_contra h
        exact hn x hx ((hf x hx).symm.trans (integral_undef h))
      exact htx.smul_const (φ x)
    · refine hi.congr ?_
      filter_upwards [h0] with x hx
      simp only [Function.uncurry_apply_pair, norm_smul]
      rw [← hf x hx, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.norm_of_nonneg (hp t ht x)]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx
  rw [integral_smul_const, hf x hx]

/-! ## Gaussian representations -/

/-- Momentum space layers. Their integral has a pole of order two. -/
noncomputable def momentumLayer (t : ℝ) (k : Space) : ℝ :=
  2 * t * Real.exp (-(π * t ^ 2) * ‖k‖ ^ 2)

/-- The Fourier-transformed layers in position space. -/
noncomputable def positionLayer (t : ℝ) (x : Space) : ℝ :=
  2 * (t ^ 2)⁻¹ * Real.exp (-(π * ‖x‖ ^ 2) * (t⁻¹) ^ 2)

theorem momentum_integral (k : Space) (hk : k ≠ 0) :
    (∫ t in Ioi (0 : ℝ), momentumLayer t k) = (π * ‖k‖ ^ 2)⁻¹ := by
  have he : -(π * ‖k‖ ^ 2) < 0 := by exact neg_neg_of_pos (by positivity)
  have h := integral_comp_rpow_Ioi_of_pos (g := fun t => Real.exp (-(π * ‖k‖ ^ 2) * t))
    (by norm_num : (0 : ℝ) < 2)
  rw [integral_exp_mul_Ioi he 0] at h
  norm_num at h
  rw [mul_inv_rev, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold momentumLayer
  ring_nf

theorem position_integral (x : Space) (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), positionLayer t x) = ‖x‖⁻¹ := by
  have h := integral_comp_rpow_Ioi (fun t => Real.exp (-(π * ‖x‖ ^ 2) * t ^ 2))
    (p := -1) (by norm_num)
  rw [integral_gaussian_Ioi] at h
  have hr : π / (π * ‖x‖ ^ 2) = ‖x‖⁻¹ ^ 2 := by field_simp
  rw [hr, Real.sqrt_sq (by positivity)] at h
  calc (∫ t in Ioi (0 : ℝ), positionLayer t x)
      = 2 * ∫ t in Ioi (0 : ℝ), (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
        Real.exp (-(π * ‖x‖ ^ 2) * (t ^ (-1 : ℝ)) ^ 2) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht' : 0 < t := ht
          rw [positionLayer, show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg ht'.le,
            Real.rpow_two, Real.rpow_neg_one, smul_eq_mul, abs_neg, abs_one, one_mul, mul_assoc]
    _ = _ := by rw [h]; ring

/-- The factor t⁻³ comes from the three spatial dimensions. -/
theorem gaussian_factor {t : ℝ} (ht : 0 < t) :
    ((π : ℂ) / ((π * t ^ 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ Space : ℂ) / 2 : ℂ) =
      ((t⁻¹ ^ 3 : ℝ) : ℂ) := by
  have hf : Module.finrank ℝ Space = 3 := by simp [Space]
  have hs : π / (π * t ^ 2) = t⁻¹ ^ 2 := by field_simp
  have h : (π / (π * t ^ 2)) ^ ((3 : ℕ) / 2 : ℝ) = t⁻¹ ^ 3 := by
    rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast, hs, Real.sqrt_sq]
    positivity
  rw [hf, ← h, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

/-- The Fourier transform of each Gaussian converts the two integrands. -/
theorem fourier_layer (φ : 𝓢(Space, ℂ)) (t : ℝ) (ht : 0 < t) :
    (∫ k, momentumLayer t k • (𝓕 φ) k) = ∫ x, positionLayer t x • φ x := by
  let b : ℂ := ((π * t ^ 2 : ℝ) : ℂ)
  let g := fun k : Space => Complex.exp (-b * ‖k‖ ^ 2)
  have hb : 0 < b.re := by
    rw [show b = ((π * t ^ 2 : ℝ) : ℂ) by rfl, Complex.ofReal_re]
    positivity
  have hg : Integrable g := by
    simpa [g] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Space)
  have hF : (∫ k, g k • (𝓕 φ) k) = ∫ x, 𝓕 g x • φ x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Space)
      Real.continuous_fourierChar continuous_inner hg φ.integrable).symm
  calc (∫ k, momentumLayer t k • (𝓕 φ) k)
      = (2 * t) • ∫ k, g k • (𝓕 φ) k := by
        rw [← integral_smul]
        congr with k
        simp only [momentumLayer, g, b, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, mul_assoc]
    _ = ∫ x, positionLayer t x • φ x := by
        rw [hF, ← integral_smul]
        congr with x
        rw [show 𝓕 g x = _ from fourier_gaussian_innerProductSpace hb x,
          show ((π : ℂ) / b) ^ ((Module.finrank ℝ Space : ℂ) / 2 : ℂ) = _ from
            gaussian_factor ht]
        have hx : -(π : ℂ) ^ 2 * ‖x‖ ^ 2 / b =
            ((-(π * ‖x‖ ^ 2) * (t⁻¹) ^ 2 : ℝ) : ℂ) := by
          unfold b
          push_cast
          have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
          have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          field_simp
        have hfactor : (2 * t) * t⁻¹ ^ 3 = 2 * (t ^ 2)⁻¹ := by field_simp
        rw [hx, positionLayer, ← hfactor]
        simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_exp,
          Complex.ofReal_mul, mul_assoc]

/-- A three-dimensional Fourier identity tested against any Schwartz function.
The 1/|k|² pole and the 1/|x| singularity are both integrated, including at zero. -/
theorem fourier_inverse_square (φ : 𝓢(Space, ℂ)) :
    (∫ k, (π * ‖k‖ ^ 2)⁻¹ • (𝓕 φ) k) = ∫ x, ‖x‖⁻¹ • φ x := by
  have hleft : Integrable (fun k => (π * ‖k‖ ^ 2)⁻¹ * ‖(𝓕 φ) k‖) := by
    simpa only [mul_inv, mul_assoc] using
      (inverse_power_integrable (𝓕 φ) 2 (by decide)).const_mul π⁻¹
  have hright : Integrable (fun x => ‖x‖⁻¹ * ‖φ x‖) := by
    simpa only [pow_one] using inverse_power_integrable φ 1 (by decide)
  rw [pair_layers (𝓕 φ) _ momentumLayer (by unfold Function.uncurry momentumLayer; fun_prop)
      (by intro t ht k; unfold momentumLayer; positivity) momentum_integral
      (by intro k hk; positivity) hleft,
    pair_layers φ _ positionLayer (by unfold Function.uncurry positionLayer; fun_prop)
      (by intro t ht x; unfold positionLayer; positivity) position_integral
      (by intro x hx; positivity) hright]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => fourier_layer φ t ht

/-! ## From the current contraction to the potential -/

/-- A purely spatial momentum in the frequency convention of Mathlib's Fourier transform. -/
noncomputable def staticMomentum (k : Space) : Four :=
  ![0, 2 * π * k 0, 2 * π * k 1, 2 * π * k 2]

/-- The tree exchange divided by the vacuum permittivity. Its sign is the sign of the cross
term of Maxwell's energy density of the two static fields
(`QEDScattering.static_exchange_field_energy`). -/
noncomputable def staticKernel (ξ q₁ q₂ ε : ℝ) (k : Space) : ℝ :=
  exchange ξ (staticMomentum k) (restCurrent q₁) (restCurrent q₂) / ε

/-- Interaction energy at displacement x. Only values away from zero have a
pointwise physical meaning. -/
noncomputable def potential (q₁ q₂ ε : ℝ) (x : Space) : ℝ :=
  q₁ * q₂ / (4 * π * ε) * ‖x‖⁻¹

theorem static_kernel_eq (ξ q₁ q₂ ε : ℝ) (k : Space) :
    staticKernel ξ q₁ q₂ ε k = q₁ * q₂ / (4 * π * ε) * (π * ‖k‖ ^ 2)⁻¹ := by
  rw [staticKernel, rest_exchange ξ q₁ q₂ _ (by rfl)]
  have h : staticMomentum k 1 ^ 2 + staticMomentum k 2 ^ 2 + staticMomentum k 3 ^ 2 =
      4 * π ^ 2 * ‖k‖ ^ 2 := by
    simp [staticMomentum, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring
  rw [h]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The exchange kernel has exactly the Coulomb transform, with the 4π fixed by
the integral and no remaining dependence on the gauge parameter. -/
theorem coulomb_from_exchange (ξ q₁ q₂ ε : ℝ) (φ : 𝓢(Space, ℂ)) :
    (∫ k, staticKernel ξ q₁ q₂ ε k • (𝓕 φ) k) =
      ∫ x, potential q₁ q₂ ε x • φ x := by
  simp only [static_kernel_eq, potential, mul_smul, integral_smul, fourier_inverse_square]

open Laplacian

theorem laplacian_symbol (φ : 𝓢(Space, ℂ)) (k : Space) :
    (𝓕 (-(Δ φ))) k = ((2 * π) ^ 2 * ‖k‖ ^ 2) • (𝓕 φ) k := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, neg_smul, neg_neg,
    FourierTransform.fourier_smul, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), mul_smul]

/-- Poisson's equation including the point source, in weak form. -/
theorem poisson_point_source (q₁ q₂ ε : ℝ) (φ : 𝓢(Space, ℂ)) :
    (∫ x, potential q₁ q₂ ε x • (-(Δ φ)) x) = (q₁ * q₂ / ε) • φ 0 := by
  have h0 : ∀ᵐ k : Space, k ≠ 0 := by simp [ae_iff]
  have hi : (∫ k, (𝓕 φ) k) = φ 0 := by
    have h := congrArg (fun f : 𝓢(Space, ℂ) => f 0)
      (fourierInv_fourier_eq (F := 𝓢(Space, ℂ)) φ)
    change (𝓕⁻ (𝓕 φ)) 0 = _ at h
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
    simpa using h
  rw [← coulomb_from_exchange 1, ← hi, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [h0] with k hk
  rw [laplacian_symbol, static_kernel_eq, smul_smul]
  congr 1
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  rw [show (4 * π * ε) = ε * (4 * π) by ring, div_mul_eq_div_div]
  field_simp
  ring

/-! ## The force -/

/-- The radial derivative of the interaction energy. -/
theorem potential_deriv (q₁ q₂ ε r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => q₁ * q₂ / (4 * π * ε) * s⁻¹)
      (-(q₁ * q₂) / (4 * π * ε * r ^ 2)) r := by
  have h := ((hasDerivAt_id' r).inv hr).const_mul (q₁ * q₂ / (4 * π * ε))
  exact h.congr_deriv (by ring)

/-- The potential has a full spatial gradient off the source. -/
theorem potential_gradient (q₁ q₂ ε : ℝ) (x : Space) (hx : x ≠ 0) :
    HasGradientAt (potential q₁ q₂ ε)
      ((-(q₁ * q₂) / (4 * π * ε * ‖x‖ ^ 3)) • x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hd
  have h := (potential_deriv q₁ q₂ ε ‖x‖ hn).comp_hasFDerivAt x hd
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  ext y
  simp [innerSL_apply_apply]
  field_simp

/-- The force is radial and falls as the inverse square of the separation. -/
theorem coulomb_force (q₁ q₂ ε : ℝ) (x : Space) (hx : x ≠ 0) :
    -gradient (potential q₁ q₂ ε) x =
      (q₁ * q₂ / (4 * π * ε * ‖x‖ ^ 2)) • (‖x‖⁻¹ • x) := by
  rw [(potential_gradient q₁ q₂ ε x hx).gradient, ← neg_smul, smul_smul]
  congr 1
  ring

/-- Positive radial force for like charges and negative radial force for unlike charges. -/
theorem force_sign (q₁ q₂ ε : ℝ) (hε : 0 < ε) (x : Space) (hx : x ≠ 0) :
    (0 < ⟪-gradient (potential q₁ q₂ ε) x, x⟫ ↔ 0 < q₁ * q₂) ∧
    (⟪-gradient (potential q₁ q₂ ε) x, x⟫ < 0 ↔ q₁ * q₂ < 0) := by
  have h : 0 < 4 * π * ε * ‖x‖ ^ 3 := by positivity
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  rw [(potential_gradient q₁ q₂ ε x hx).gradient, ← neg_smul, neg_div, neg_neg,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · rw [mul_pos_iff_of_pos_right hn, div_pos_iff_of_pos_right h]
  · rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hn, ← neg_div,
      div_pos_iff_of_pos_right h, neg_pos]

/-! ## The coupling in SI units -/

/-- The four quantities are e, ħ, c and ε₀, in that order. For rational exponents,
vanishing powers of charge, length, mass and time leave exactly one free exponent.
Taking e squared fixes the other three exponents to -1. -/
theorem dimensionless_iff (a b d f : ℚ) :
    (a + 2 * f = 0 ∧ 2 * b + d - 3 * f = 0 ∧ b - f = 0 ∧ -b - d + 2 * f = 0) ↔
    (b = -a / 2 ∧ d = -a / 2 ∧ f = -a / 2) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, _⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- The fine-structure constant with the 4π from the three-dimensional Green function. -/
noncomputable def alpha (e ħ c ε : ℝ) : ℝ := e ^ 2 / (4 * π * ε * ħ * c)

/-- The ratio of the interaction energy of equal charges to ħc/r is independent
of the separation. This fixes the normalization that units alone leave free. -/
theorem alpha_eq_ratio (e ħ c ε : ℝ) (x : Space) (hx : x ≠ 0) :
    potential e e ε x / (ħ * c / ‖x‖) = alpha e ħ c ε := by
  unfold potential alpha
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp

/-- A change of numerical units of charge, length, mass or time leaves α fixed.
Q, L, M and T are the multipliers of the numerical values in those units. -/
theorem alpha_unit_change (e ħ c ε Q L M T : ℝ)
    (hQ : Q ≠ 0) (hL : L ≠ 0) (hM : M ≠ 0) (hT : T ≠ 0) :
    alpha (Q * e) (L ^ 2 * M / T * ħ) (L / T * c) (Q ^ 2 * T ^ 2 / (M * L ^ 3) * ε) =
      alpha e ħ c ε := by
  unfold alpha
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
  field_simp

/-- Every positive value can be attained if the charge is free. This is algebra on the
formula only. That the equations of the theory leave the charge free is a separate fact:
`QEDGauge.example_maxwell_dirac` solves the coupled equations of Dirac and Maxwell for every
real value of the charge, in a simple massless solution where the charge enters through
Maxwell's equation only. -/
theorem alpha_free (a ħ c ε : ℝ) (ha : 0 < a) (hh : 0 < ħ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ e > 0, alpha e ħ c ε = a := by
  refine ⟨Real.sqrt (a * (4 * π * ε * ħ * c)), by positivity, ?_⟩
  rw [alpha, Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]

/-- Elementary charge in coulombs, exact in the SI. -/
noncomputable def chargeSI : ℝ := 1.602176634e-19

/-- Planck constant h in joule seconds, exact in the SI. -/
noncomputable def planckSI : ℝ := 6.62607015e-34

/-- The reduced Planck constant is h/(2π). This form avoids rounding ħ. -/
theorem inverse_alpha_SI (ε : ℝ) :
    (alpha chargeSI (planckSI / (2 * π)) Scales.c_SI ε)⁻¹ =
      2 * ε * planckSI * Scales.c_SI / chargeSI ^ 2 := by
  rw [alpha, inv_div]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

/-- For ε₀ within one quoted standard uncertainty of the 2022 CODATA central value,
8.8541878188(14) × 10⁻¹² F/m, inverse α lies between these bounds.
The standard uncertainty supplies the premise for this conditional calculation.
See https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf
In the revised SI the charge and h are exact, and CODATA computes ε₀ = e²/(2αhc) from the
measured α, which is `inverse_alpha_SI` read backwards. So this is a check of the formula,
the 4π and the units against CODATA, not an independent measurement of α. -/
theorem inverse_alpha_bounds (ε : ℝ) (lo : 8.8541878174e-12 ≤ ε)
    (hi : ε ≤ 8.8541878202e-12) :
    137.03599915 < (alpha chargeSI (planckSI / (2 * π)) Scales.c_SI ε)⁻¹ ∧
    (alpha chargeSI (planckSI / (2 * π)) Scales.c_SI ε)⁻¹ < 137.03599920 := by
  rw [inverse_alpha_SI]
  unfold chargeSI planckSI Scales.c_SI
  norm_num at *
  constructor <;> linarith

/-- The central CODATA value of ε₀ gives α⁻¹ close to 137.036. Since that value of ε₀ is
computed from the measured α, this is a consistency check, as in `inverse_alpha_bounds`. -/
theorem inverse_alpha_value :
    137.03599915 < (alpha chargeSI (planckSI / (2 * π)) Scales.c_SI 8.8541878188e-12)⁻¹ ∧
    (alpha chargeSI (planckSI / (2 * π)) Scales.c_SI 8.8541878188e-12)⁻¹ < 137.03599920 :=
  inverse_alpha_bounds _ (by norm_num) (by norm_num)

end FromAxioms.QEDCoulomb
