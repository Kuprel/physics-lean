import math.EuclideanWordLinks

/-!
# Paths that wind around the circle give the continuum U(1) theory

Two-dimensional U(1) gauge theory on a spatial circle has two descriptions. On the gauge side
the electric flux `m` costs `τ m²/2` per unit of time, where `τ` is the squared coupling times
the length of the circle. The transfer kernel between two holonomy angles is then the flux sum
`∑ₘ e^{-τ m²/2} e^{i m (θ' - θ)}`. On the other side the holonomy moves like a Brownian path on
the circle for time `τ`. Unrolled onto the line, a path from `θ` to `θ'` may wind `n` times
around the circle, and the kernel is the winding sum `∑ₙ e^{-(θ' - θ - 2π n)²/(2τ)}`. Each term
is the weight of a classical solution with `n` quanta of magnetic flux.

This file builds a regulated theory, in the sense of row 7e, from the winding sum alone: its
transfer step, its positive ground state and the Wilson-loop probes of row 7g. Every term of
the winding sum is positive, so the kernel is bounded below. Poisson summation, from Mathlib,
equates the two sums up to the factor `√(2π/τ)`. That gives the bound above, the eigenvalues
and reflection positivity. The Fourier series is then an exact dictionary between the winding
theory and the continuum flux theory `u1Limit τ`, so their tables agree. Wilson's lattice
tables, on one link or on a circle of links, converge to the tables of the winding theory.

This is the simplest case of the winding form of two-dimensional gauge theory. For U(N) at
large N the analogous expansion is Gross and Taylor's sum over string worldsheets, which is not
proved here.
-/
namespace Theory.EuclideanWord.Winding
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Kernel Flux CyclicDictionary
open scoped InnerProductSpace ComplexConjugate Real

local notation "𝕋" => AddCircle (2 * π)
local notation "μ𝕋" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

/-! ## The winding sum -/

/-- The weight `e^{-θ²/(2τ)}` of the Brownian paths on the line that move by `θ` in time
`τ`. -/
def pathWeight (τ θ : ℝ) : ℝ := Real.exp (-(θ ^ 2 / (2 * τ)))

theorem pathWeight_pos (τ θ : ℝ) : 0 < pathWeight τ θ := Real.exp_pos _

theorem pathWeight_neg (τ θ : ℝ) : pathWeight τ (-θ) = pathWeight τ θ := by
  rw [pathWeight, pathWeight, neg_sq]

/-- The winding sum: the paths on the line from `0` to `θ - 2π n`, which are the paths on the
circle that wind `n` times, summed over `n`. -/
def windSum (τ θ : ℝ) : ℝ := ∑' n : ℤ, pathWeight τ (θ - 2 * π * n)

theorem pathWeight_summable {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    Summable fun n : ℤ => pathWeight τ (θ - 2 * π * n) := by
  have hT : 0 < 2 * π / τ := div_pos Real.two_pi_pos hτ
  refine Summable.of_nonneg_of_le (fun n => (pathWeight_pos τ _).le) (fun n => ?_)
    ((summable_pow_mul_jacobiTheta₂_term_bound (|θ| / τ) hT 0).mul_left
      (Real.exp (-(θ ^ 2 / (2 * τ)))))
  have h1 : (n : ℝ) * θ ≤ |(n : ℝ)| * |θ| := by
    rw [← abs_mul]
    exact le_abs_self _
  have e1 : -((θ - 2 * π * n) ^ 2 / (2 * τ)) =
      (-(θ ^ 2 / 2) + 2 * π * ((n : ℝ) * θ) - 2 * π ^ 2 * (n : ℝ) ^ 2) / τ := by
    ring
  have e2 : -(θ ^ 2 / (2 * τ)) + -π * (2 * π / τ * (n : ℝ) ^ 2 - 2 * (|θ| / τ) * |(n : ℝ)|) =
      (-(θ ^ 2 / 2) + 2 * π * (|(n : ℝ)| * |θ|) - 2 * π ^ 2 * (n : ℝ) ^ 2) / τ := by
    ring
  simp only [pow_zero, one_mul, Int.cast_abs]
  rw [pathWeight, ← Real.exp_add, Real.exp_le_exp, e1, e2, div_le_div_iff_of_pos_right hτ]
  linarith [mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le]

theorem windSum_periodic (τ : ℝ) : Function.Periodic (windSum τ) (2 * π) := by
  intro θ
  have h := (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ => pathWeight τ (θ - 2 * π * n))
  unfold windSum
  rw [← h]
  refine tsum_congr fun n => ?_
  show pathWeight τ (θ + 2 * π - 2 * π * n) = pathWeight τ (θ - 2 * π * ((n - 1 : ℤ) : ℝ))
  push_cast
  congr 1
  ring

theorem windSum_neg (τ θ : ℝ) : windSum τ (-θ) = windSum τ θ := by
  have h := (Equiv.neg ℤ).tsum_eq (fun n : ℤ => pathWeight τ (θ - 2 * π * n))
  unfold windSum
  rw [← h]
  refine tsum_congr fun n => ?_
  show pathWeight τ (-θ - 2 * π * n) = pathWeight τ (θ - 2 * π * ((-n : ℤ) : ℝ))
  rw [← pathWeight_neg τ (θ - 2 * π * ((-n : ℤ) : ℝ))]
  push_cast
  congr 1
  ring

/-- The winding sum as a function on the circle. -/
def windCircle (τ : ℝ) : 𝕋 → ℝ := (windSum_periodic τ).lift

theorem windCircle_coe (τ θ : ℝ) : windCircle τ (θ : 𝕋) = windSum τ θ := rfl

theorem windSum_lower {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    Real.exp (-(π ^ 2 / (2 * τ))) ≤ windSum τ θ := by
  have h : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  obtain ⟨r, hr⟩ : ∃ r : ℤ, |θ / (2 * π) - r| ≤ 1 / 2 :=
    ⟨round (θ / (2 * π)), abs_sub_round _⟩
  have e : θ - 2 * π * r = 2 * π * (θ / (2 * π) - r) := by linear_combination (-θ) * h
  have h2 : |θ - 2 * π * r| ≤ π := by
    rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
    linarith [mul_le_mul_of_nonneg_left hr Real.two_pi_pos.le]
  have h3 : Real.exp (-(π ^ 2 / (2 * τ))) ≤ pathWeight τ (θ - 2 * π * r) := by
    rw [pathWeight, Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2)
      (by linarith)
  exact h3.trans ((pathWeight_summable hτ θ).le_tsum r fun j _ => (pathWeight_pos τ _).le)

theorem windSum_pos {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) : 0 < windSum τ θ :=
  (Real.exp_pos _).trans_le (windSum_lower hτ θ)

theorem windCircle_lower {τ : ℝ} (hτ : 0 < τ) (z : 𝕋) :
    Real.exp (-(π ^ 2 / (2 * τ))) ≤ windCircle τ z :=
  QuotientAddGroup.induction_on z fun θ => windSum_lower hτ θ

theorem windCircle_neg (τ : ℝ) (z : 𝕋) : windCircle τ (-z) = windCircle τ z :=
  QuotientAddGroup.induction_on z fun θ => by
    show windCircle τ (-(θ : 𝕋)) = windSum τ θ
    rw [← AddCircle.coe_neg]
    exact windSum_neg τ θ

/-! ## The flux sum and Poisson summation -/

/-- The weight `e^{-τ m²/2}` of the electric flux `m`. -/
def fluxWeight (τ : ℝ) (m : ℤ) : ℝ := Real.exp (-(τ * ((m : ℝ) ^ 2 / 2)))

theorem fluxWeight_pos (τ : ℝ) (m : ℤ) : 0 < fluxWeight τ m := Real.exp_pos _

theorem fluxWeight_zero (τ : ℝ) : fluxWeight τ 0 = 1 := by simp [fluxWeight]

theorem fluxWeight_neg (τ : ℝ) (m : ℤ) : fluxWeight τ (-m) = fluxWeight τ m := by
  rw [fluxWeight, fluxWeight, Int.cast_neg, neg_sq]

theorem fluxWeight_summable {τ : ℝ} (hτ : 0 < τ) : Summable (fluxWeight τ) := by
  have hT : 0 < τ / (2 * π) := div_pos hτ Real.two_pi_pos
  have h : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, fluxWeight]
  congr 1
  linear_combination (-(τ * (n : ℝ) ^ 2 / 2)) * h

/-- The flux sum `∑ₘ e^{-τ m²/2} e^{i m θ}` as a function on the circle. -/
def fluxSum (τ : ℝ) (z : 𝕋) : ℂ := ∑' m : ℤ, (fluxWeight τ m : ℂ) * AddCircle.fourier m z

theorem norm_fourier_apply (m : ℤ) (z : 𝕋) : ‖AddCircle.fourier m z‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

theorem fluxTerm_norm (τ : ℝ) (m : ℤ) (z : 𝕋) :
    ‖(fluxWeight τ m : ℂ) * AddCircle.fourier m z‖ = fluxWeight τ m := by
  rw [norm_mul, norm_fourier_apply, mul_one, Complex.norm_of_nonneg (fluxWeight_pos τ m).le]

theorem fluxSum_cont {τ : ℝ} (hτ : 0 < τ) : Continuous (fluxSum τ) := by
  show Continuous fun z => ∑' m : ℤ, (fluxWeight τ m : ℂ) * AddCircle.fourier m z
  exact continuous_tsum (f := fun (m : ℤ) (z : 𝕋) => (fluxWeight τ m : ℂ) * AddCircle.fourier m z)
    (fun m => continuous_const.mul (AddCircle.fourier m).continuous) (fluxWeight_summable hτ)
    (fun m z => (fluxTerm_norm τ m z).le)

theorem fluxSum_norm_le {τ : ℝ} (hτ : 0 < τ) (z : 𝕋) :
    ‖fluxSum τ z‖ ≤ ∑' m, fluxWeight τ m := by
  have hs : Summable fun m : ℤ => ‖(fluxWeight τ m : ℂ) * AddCircle.fourier m z‖ := by
    simp only [fluxTerm_norm]
    exact fluxWeight_summable hτ
  calc ‖fluxSum τ z‖ ≤ ∑' m, ‖(fluxWeight τ m : ℂ) * AddCircle.fourier m z‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' m, fluxWeight τ m := tsum_congr fun m => fluxTerm_norm τ m z

theorem fluxSum_zero (τ : ℝ) : fluxSum τ 0 = ((∑' m, fluxWeight τ m : ℝ) : ℂ) := by
  rw [fluxSum, Complex.ofReal_tsum]
  exact tsum_congr fun m => by rw [AddCircle.fourier_eval_zero, mul_one]

/-- The Jacobi factor `√(2π/τ)` of Poisson summation. -/
def jacobiFactor (τ : ℝ) : ℝ := 1 / (τ / (2 * π)) ^ (1 / 2 : ℝ)

theorem jacobiFactor_pos {τ : ℝ} (hτ : 0 < τ) : 0 < jacobiFactor τ :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (div_pos hτ Real.two_pi_pos) _)

theorem jacobiFactor_eq {τ : ℝ} (hτ : 0 < τ) : jacobiFactor τ = Real.sqrt (2 * π / τ) := by
  rw [jacobiFactor, Real.sqrt_eq_rpow, one_div,
    ← Real.inv_rpow (div_pos hτ Real.two_pi_pos).le, inv_div]

/-- **Poisson summation.** The flux sum is `√(2π/τ)` times the winding sum. -/
theorem fluxSum_coe {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    fluxSum τ (θ : 𝕋) = ((jacobiFactor τ * windSum τ θ : ℝ) : ℂ) := by
  have h : (π : ℂ) * (π : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha : 0 < ((τ / (2 * π) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact div_pos hτ Real.two_pi_pos
  have e1 : ∀ m : ℤ, (fluxWeight τ m : ℂ) * AddCircle.fourier m (θ : 𝕋) =
      Complex.exp (-(π : ℂ) * ((τ / (2 * π) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
        2 * (π : ℂ) * (((θ / (2 * π) : ℝ) : ℂ) * Complex.I) * (m : ℂ)) := by
    intro m
    rw [AddCircle.fourier_coe_apply, fluxWeight, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination ((τ : ℂ) * (m : ℂ) ^ 2 / 2) * h
  have hI : ∀ x : ℂ, Complex.I * (x * Complex.I) = -x := fun x => by
    rw [mul_comm x, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have e2 : ∀ n : ℤ, Complex.exp (-(π : ℂ) / ((τ / (2 * π) : ℝ) : ℂ) *
      ((n : ℂ) + Complex.I * (((θ / (2 * π) : ℝ) : ℂ) * Complex.I)) ^ 2) =
        ((pathWeight τ (θ - 2 * π * n) : ℝ) : ℂ) := by
    intro n
    rw [hI, pathWeight, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [div_div_eq_mul_div]
    linear_combination (2 * (π : ℂ) * (n : ℂ) * (θ : ℂ) * (τ : ℂ)⁻¹ -
      (θ : ℂ) ^ 2 * (τ : ℂ)⁻¹ / 2 * ((π : ℂ) * (π : ℂ)⁻¹ + 1)) * h
  have hc : ((τ / (2 * π) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (((τ / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (div_pos hτ Real.two_pi_pos).le]
    norm_num
  calc fluxSum τ (θ : 𝕋)
      = ∑' m : ℤ, Complex.exp (-(π : ℂ) * ((τ / (2 * π) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
          2 * (π : ℂ) * (((θ / (2 * π) : ℝ) : ℂ) * Complex.I) * (m : ℂ)) := tsum_congr e1
    _ = 1 / ((τ / (2 * π) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-(π : ℂ) /
          ((τ / (2 * π) : ℝ) : ℂ) *
            ((n : ℂ) + Complex.I * (((θ / (2 * π) : ℝ) : ℂ) * Complex.I)) ^ 2) :=
        Complex.tsum_exp_neg_quadratic ha _
    _ = ((jacobiFactor τ * windSum τ θ : ℝ) : ℂ) := by
        rw [tsum_congr e2, ← Complex.ofReal_tsum, hc, jacobiFactor, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_one, windSum]

theorem fluxSum_eq {τ : ℝ} (hτ : 0 < τ) (z : 𝕋) :
    fluxSum τ z = ((jacobiFactor τ * windCircle τ z : ℝ) : ℂ) :=
  QuotientAddGroup.induction_on z fun θ => fluxSum_coe hτ θ

theorem windCircle_eq {τ : ℝ} (hτ : 0 < τ) (z : 𝕋) :
    windCircle τ z = (fluxSum τ z).re / jacobiFactor τ := by
  rw [fluxSum_eq hτ z, Complex.ofReal_re, mul_div_cancel_left₀ _ (jacobiFactor_pos hτ).ne']

theorem windCircle_cont {τ : ℝ} (hτ : 0 < τ) : Continuous (windCircle τ) := by
  rw [show windCircle τ = fun z => (fluxSum τ z).re / jacobiFactor τ from
    funext (windCircle_eq hτ)]
  exact (Complex.continuous_re.comp (fluxSum_cont hτ)).div_const _

/-- The partition function `∑ₘ e^{-τ m²/2}` is `√(2π/τ)` times the winding sum at zero. -/
theorem fluxWeight_tsum {τ : ℝ} (hτ : 0 < τ) :
    ∑' m, fluxWeight τ m = jacobiFactor τ * windSum τ 0 := by
  have h : fluxSum τ 0 = ((jacobiFactor τ * windSum τ 0 : ℝ) : ℂ) := fluxSum_coe hτ 0
  rw [fluxSum_zero] at h
  exact Complex.ofReal_injective h

theorem fluxWeight_tsum_pos {τ : ℝ} (hτ : 0 < τ) : 0 < ∑' m, fluxWeight τ m := by
  rw [fluxWeight_tsum hτ]
  exact mul_pos (jacobiFactor_pos hτ) (windSum_pos hτ 0)

/-- The winding sum is largest at zero, because its flux form has positive coefficients. -/
theorem windSum_le {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) : windSum τ θ ≤ windSum τ 0 := by
  have h1 : jacobiFactor τ * windSum τ θ ≤ jacobiFactor τ * windSum τ 0 := by
    have e : jacobiFactor τ * windSum τ θ = (fluxSum τ θ).re := by
      rw [fluxSum_coe hτ, Complex.ofReal_re]
    rw [e, ← fluxWeight_tsum hτ]
    exact (Complex.re_le_norm _).trans (fluxSum_norm_le hτ _)
  exact le_of_mul_le_mul_left h1 (jacobiFactor_pos hτ)

theorem windCircle_le {τ : ℝ} (hτ : 0 < τ) (z : 𝕋) : windCircle τ z ≤ windSum τ 0 :=
  QuotientAddGroup.induction_on z fun θ => windSum_le hτ θ

/-- **Electric fluxes and instantons on the torus.** The partition function `∑ₘ e^{-τ m²/2}`
of the continuum theory on a torus is `√(2π/τ)` times the sum of `e^{-2π² n²/τ}` over the
magnetic flux `n` of the classical solutions. This is Jacobi's transformation, proved in Mathlib
by Poisson summation. -/
theorem flux_instanton {τ : ℝ} (hτ : 0 < τ) :
    ∑' m : ℤ, Real.exp (-(τ * ((m : ℝ) ^ 2 / 2))) =
      Real.sqrt (2 * π / τ) * ∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / τ)) := by
  have e : windSum τ 0 = ∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / τ)) := by
    unfold windSum
    refine tsum_congr fun n => ?_
    rw [pathWeight]
    congr 1
    ring
  show ∑' m : ℤ, fluxWeight τ m = _
  rw [fluxWeight_tsum hτ, jacobiFactor_eq hτ, e]

/-! ## The winding theory -/

/-- One transfer step of the winding theory. Its kernel is the winding sum for time `τ`,
divided by its maximum `windSum τ 0`. -/
abbrev windStep (τ : ℝ) (hτ : 0 < τ) : WilsonTransfer.Step 𝕋 where
  μ := μ𝕋
  prob := inferInstance
  K x y := windCircle τ (y - x) / windSum τ 0
  cont := by
    show Continuous fun p : 𝕋 × 𝕋 => windCircle τ (p.2 - p.1) / windSum τ 0
    exact ((windCircle_cont hτ).comp (continuous_snd.sub continuous_fst)).div_const _
  δ := Real.exp (-(π ^ 2 / (2 * τ))) / windSum τ 0
  pos := div_pos (Real.exp_pos _) (windSum_pos hτ 0)
  le := (div_le_one₀ (windSum_pos hτ 0)).mpr (windSum_lower hτ 0)
  range x y := ⟨div_le_div_of_nonneg_right (windCircle_lower hτ _) (windSum_pos hτ 0).le,
    (div_le_one₀ (windSum_pos hτ 0)).mpr (windCircle_le hτ _)⟩

theorem windSymm (τ : ℝ) (hτ : 0 < τ) (x y : 𝕋) :
    (windStep τ hτ).K x y = (windStep τ hτ).K y x := by
  show windCircle τ (y - x) / windSum τ 0 = windCircle τ (x - y) / windSum τ 0
  rw [← neg_sub x y, windCircle_neg]

/-! ## The Fourier modes diagonalize the transfer step -/

theorem integral_mode (j : ℤ) : ∫ z, AddCircle.fourier j z ∂μ𝕋 = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index h Real.two_pi_pos)

/-- The Fourier coefficients of the flux sum are the flux weights. -/
theorem fluxSum_coeff {τ : ℝ} (hτ : 0 < τ) (m : ℤ) :
    ∫ z, fluxSum τ z * AddCircle.fourier m z ∂μ𝕋 = (fluxWeight τ m : ℂ) := by
  have hF : ∀ k : ℤ, Integrable (fun z => (fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z) μ𝕋 :=
    fun k => ((continuous_const.mul (AddCircle.fourier k).continuous).mul
      (AddCircle.fourier m).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : ∀ k : ℤ, ∫ z, ‖(fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z‖ ∂μ𝕋 =
      fluxWeight τ k := by
    intro k
    have e : ∀ z : 𝕋, ‖(fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z‖ = fluxWeight τ k :=
      fun z => by rw [norm_mul, fluxTerm_norm, norm_fourier_apply, mul_one]
    simp only [e, integral_const, probReal_univ, one_smul]
  have hs : Summable fun k : ℤ =>
      ∫ z, ‖(fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z‖ ∂μ𝕋 := by
    simp only [hn]
    exact fluxWeight_summable hτ
  have e1 : ∀ z, fluxSum τ z * AddCircle.fourier m z =
      ∑' k : ℤ, (fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z :=
    fun z => by rw [fluxSum, tsum_mul_right]
  have e2 : ∀ k : ℤ, ∫ z, (fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z ∂μ𝕋 =
      if k = -m then (fluxWeight τ m : ℂ) else 0 := by
    intro k
    have e : ∀ z : 𝕋, (fluxWeight τ k : ℂ) * AddCircle.fourier k z * AddCircle.fourier m z =
        (fluxWeight τ k : ℂ) * AddCircle.fourier (k + m) z :=
      fun z => by rw [mul_assoc, AddCircle.fourier_add]
    simp only [e]
    rw [integral_const_mul, integral_mode]
    by_cases hk : k = -m
    · subst hk
      rw [ite_eq_left (neg_add_cancel m), ite_eq_left rfl, fluxWeight_neg, mul_one]
    · rw [ite_eq_right (fun h' => hk (by omega)), ite_eq_right hk, mul_zero]
  simp only [e1]
  rw [← integral_tsum_of_summable_integral_norm hF hs]
  simp only [e2]
  exact tsum_ite_eq (-m) (fun _ => (fluxWeight τ m : ℂ))

theorem windCircle_coeff {τ : ℝ} (hτ : 0 < τ) (m : ℤ) :
    ∫ z, (windCircle τ z : ℂ) * AddCircle.fourier m z ∂μ𝕋 =
      ((fluxWeight τ m / jacobiFactor τ : ℝ) : ℂ) := by
  have hs : (jacobiFactor τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jacobiFactor_pos hτ).ne'
  have e : ∀ z, (windCircle τ z : ℂ) * AddCircle.fourier m z =
      (jacobiFactor τ : ℂ)⁻¹ * (fluxSum τ z * AddCircle.fourier m z) := fun z => by
    rw [fluxSum_eq hτ z, Complex.ofReal_mul, mul_assoc, inv_mul_cancel_left₀ hs]
  simp only [e]
  rw [integral_const_mul, fluxSum_coeff hτ, Complex.ofReal_div, div_eq_inv_mul]

/-- The eigenvalue of the Fourier mode `m`: its flux weight divided by the partition
function. -/
def eig (τ : ℝ) (m : ℤ) : ℝ := fluxWeight τ m / ∑' k, fluxWeight τ k

theorem eig_pos {τ : ℝ} (hτ : 0 < τ) (m : ℤ) : 0 < eig τ m :=
  div_pos (fluxWeight_pos τ m) (fluxWeight_tsum_pos hτ)

theorem eig_le {τ : ℝ} (hτ : 0 < τ) (m : ℤ) : eig τ m ≤ 1 :=
  (div_le_one₀ (fluxWeight_tsum_pos hτ)).mpr
    ((fluxWeight_summable hτ).le_tsum m fun j _ => (fluxWeight_pos τ j).le)

theorem eig_abs {τ : ℝ} (hτ : 0 < τ) (m : ℤ) : |eig τ m| ≤ 1 :=
  abs_le_one (eig_pos hτ m).le (eig_le hτ m)

theorem eig_ratio {τ : ℝ} (hτ : 0 < τ) (m : ℤ) : (eig τ 0)⁻¹ * eig τ m = fluxWeight τ m := by
  unfold eig
  rw [fluxWeight_zero, one_div, inv_inv, mul_comm,
    div_mul_cancel₀ _ (fluxWeight_tsum_pos hτ).ne']

theorem kfun_fourier {τ : ℝ} (hτ : 0 < τ) (m : ℤ) :
    kfun (windStep τ hτ) (ℓ[windStep τ hτ] (AddCircle.fourier m)) = ((eig τ m : ℝ) : ℂ) • AddCircle.fourier m := by
  ext x
  rw [kfun_vec, smul_apply, smul_eq_mul]
  change ∫ y, ((windStep τ hτ).K x y : ℂ) * AddCircle.fourier m y ∂μ𝕋 = _
  have h1 : ∫ y, ((windStep τ hτ).K x y : ℂ) * AddCircle.fourier m y ∂μ𝕋 =
      ∫ z, ((windStep τ hτ).K x (x + z) : ℂ) * AddCircle.fourier m (x + z) ∂μ𝕋 :=
    (integral_add_left_eq_self (fun y => ((windStep τ hτ).K x y : ℂ) * AddCircle.fourier m y) x).symm
  have h2 : ∀ z, ((windStep τ hτ).K x (x + z) : ℂ) * AddCircle.fourier m (x + z) =
      (AddCircle.fourier m x * (((windSum τ 0)⁻¹ : ℝ) : ℂ)) * ((windCircle τ z : ℂ) * AddCircle.fourier m z) := by
    intro z
    have hk : (windStep τ hτ).K x (x + z) = windCircle τ z / windSum τ 0 := by
      show windCircle τ (x + z - x) / windSum τ 0 = _
      rw [add_sub_cancel_left]
    rw [hk, Abelian.fourier_shift, div_eq_mul_inv, Complex.ofReal_mul]
    ring
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, windCircle_coeff hτ, eig, fluxWeight_tsum hτ]
  push_cast
  ring

theorem act_one {τ : ℝ} (hτ : 0 < τ) (x : 𝕋) :
    (windStep τ hτ).act 1 x = eig τ 0 * (1 : C(𝕋, ℝ)) x := by
  have e : cplx (1 : C(𝕋, ℝ)) = AddCircle.fourier 0 := by
    ext y
    simp [cplx]
  have h := DFunLike.congr_fun (kfun_real (windStep τ hτ) 1) x
  rw [e, kfun_fourier hτ, smul_apply, AddCircle.fourier_zero, smul_eq_mul, mul_one] at h
  have h3 : eig τ 0 = (windStep τ hτ).act 1 x := Complex.ofReal_injective h
  rw [one_apply, mul_one]
  exact h3.symm

/-- The constant function is the positive ground state. -/
def windGround (τ : ℝ) (hτ : 0 < τ) : Ground (windStep τ hτ) where
  r := eig τ 0
  f := 1
  pos := eig_pos hτ 0
  fpos _ := by simp
  eigen x := act_one hτ x

/-! ## Reflection positivity from the flux form -/

/-- The Fourier series, from the flux space onto the square-integrable functions of the
angle. -/
def windU (τ : ℝ) (hτ : 0 < τ) : L2 ℤ ≃ₗᵢ[ℂ] Lp ℂ 2 (windStep τ hτ).μ :=
  (AddCircle.fourierBasis (T := 2 * π)).repr.symm

theorem windU_single {τ : ℝ} (hτ : 0 < τ) (m : ℤ) (z : ℂ) :
    windU τ hτ (lp.single 2 m z) = z • ℓ[windStep τ hτ] (AddCircle.fourier m) := by
  have e : (lp.single 2 m z : L2 ℤ) = z • (lp.single 2 m (1 : ℂ) : L2 ℤ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have h : windU τ hτ (lp.single 2 m (1 : ℂ)) = ℓ[windStep τ hτ] (AddCircle.fourier m) :=
    ((AddCircle.fourierBasis (T := 2 * π)).repr_symm_single m).trans (congrFun AddCircle.coe_fourierBasis m)
  rw [e, map_smul]
  exact congrArg (fun v => z • v) h

theorem windU_ket {τ : ℝ} (hτ : 0 < τ) (m : ℤ) :
    windU τ hτ (ket m) = ℓ[windStep τ hτ] (AddCircle.fourier m) :=
  (windU_single hτ m 1).trans (one_smul ℂ _)

/-- The transfer operator is diagonal in the Fourier basis, with the eigenvalues `eig τ m`. -/
theorem op_windU {τ : ℝ} (hτ : 0 < τ) (v : L2 ℤ) :
    op (windStep τ hτ) (windU τ hτ v) = windU τ hτ (diag (eig τ) (eig_abs hτ) v) := by
  have h := Abelian.ext_single
    ((op (windStep τ hτ)).comp (windU τ hτ).toLinearIsometry.toContinuousLinearMap)
    ((windU τ hτ).toLinearIsometry.toContinuousLinearMap.comp (diag (eig τ) (eig_abs hτ)))
    (fun m => by
      show op (windStep τ hτ) (windU τ hτ (lp.single 2 m 1)) =
        windU τ hτ (diag (eig τ) (eig_abs hτ) (lp.single 2 m 1))
      rw [diag_single, map_smul, windU_single, one_smul, op_apply, kfun_fourier hτ, map_smul])
  exact DFunLike.congr_fun h v

/-- **Reflection positivity of the winding kernel**, from its flux form: the eigenvalues
`eig τ m` are positive. -/
theorem windRP (τ : ℝ) (hτ : 0 < τ) (u : C(𝕋, ℝ)) :
    0 ≤ ∫ x, u x * (windStep τ hτ).act u x ∂(windStep τ hτ).μ := by
  obtain ⟨v, hv⟩ := (windU τ hτ).surjective (ℓ[windStep τ hτ] (cplx u))
  have h1 : ⟪ℓ[windStep τ hτ] (cplx u), op (windStep τ hτ) (ℓ[windStep τ hτ] (cplx u))⟫_ℂ =
      ((∫ x, u x * (windStep τ hτ).act u x ∂(windStep τ hτ).μ : ℝ) : ℂ) := by
    rw [op_real, inner_real]
  have h2 : ⟪ℓ[windStep τ hτ] (cplx u), op (windStep τ hτ) (ℓ[windStep τ hτ] (cplx u))⟫_ℂ =
      ⟪v, diag (eig τ) (eig_abs hτ) v⟫_ℂ := by
    rw [← hv, op_windU, LinearIsometryEquiv.inner_map_map]
  have h3 := (diag_pos (eig τ) (eig_abs hτ) fun m => (eig_pos hτ m).le).2 v
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re] at h3
  have h4 := congrArg Complex.re (h1.symm.trans h2)
  rw [Complex.ofReal_re] at h4
  rw [h4]
  exact h3

/-! ## The winding theory as a regulated theory -/

/-- **The winding theory**: the winding sum as the transfer kernel of a
regulated theory of row 7e, with the Wilson-loop probes of row 7g. -/
def windingTheory (τ : ℝ) (hτ : 0 < τ) : Data ℝ where
  X := 𝕋
  T := windStep τ hτ
  g := windGround τ hτ
  symm := windSymm τ hτ
  rp := windRP τ hτ
  a := Abelian.wprobe
  unit := Abelian.wprobe_unit
  cont := Abelian.wprobe_cont

/-- Its sample: the normalized transfer step, the constant vacuum and the Wilson-loop
probes. -/
def windSample (τ : ℝ) (hτ : 0 < τ) : Sample ℝ (Lp ℂ 2 (windStep τ hτ).μ) :=
  Kernel.sample (windStep τ hτ) (windGround τ hτ) (windSymm τ hτ) (windRP τ hτ) Abelian.wprobe
    Abelian.wprobe_unit

theorem windingTheory_table (τ : ℝ) (hτ : 0 < τ) :
    (windingTheory τ hτ).table = (windSample τ hτ).table := rfl

/-- **The flux form of the transfer matrix, derived from the winding sum.** The normalized
transfer step multiplies the Fourier mode `m` by `e^{-τ m²/2}`. -/
theorem T_fourier {τ : ℝ} (hτ : 0 < τ) (m : ℤ) :
    (windSample τ hτ).T (ℓ[windStep τ hτ] (AddCircle.fourier m)) =
      (fluxWeight τ m : ℂ) • ℓ[windStep τ hτ] (AddCircle.fourier m) := by
  change ((eig τ 0 : ℝ) : ℂ)⁻¹ • op (windStep τ hτ) (ℓ[windStep τ hτ] (AddCircle.fourier m)) = _
  rw [op_apply, kfun_fourier hτ, map_smul, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, eig_ratio hτ]

theorem A_fourier {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (m : ℤ) :
    (windSample τ hτ).A x (ℓ[windStep τ hτ] (AddCircle.fourier m)) =
      (1/2 : ℂ) • ℓ[windStep τ hτ] (AddCircle.fourier m) +
        (phase x / 4) • ℓ[windStep τ hτ] (AddCircle.fourier (m + 1)) +
          (conj (phase x) / 4) • ℓ[windStep τ hτ] (AddCircle.fourier (m - 1)) := by
  change mult (windStep τ hτ) (Abelian.wprobe x) (ℓ[windStep τ hτ] (AddCircle.fourier m)) = _
  rw [mult_vec, Abelian.probe_fourier, map_add, map_add, map_smul, map_smul, map_smul]

/-! ## The dictionary -/

/-- The vacua correspond: flux zero is the constant function. -/
theorem U_vac {τ : ℝ} (hτ : 0 < τ) : windU τ hτ (u1Limit τ hτ.le).Ω = (windSample τ hτ).Ω := by
  have e : cplx (1 : C(𝕋, ℝ)) = AddCircle.fourier 0 := by
    ext y
    simp [cplx]
  have hn : ‖ℓ[windStep τ hτ] (AddCircle.fourier 0)‖ = 1 := (AddCircle.orthonormal_fourier (T := 2 * π)).1 0
  change windU τ hτ (lp.single 2 0 1) =
    ((‖ℓ[windStep τ hτ] (cplx 1)‖ : ℂ)⁻¹) • ℓ[windStep τ hτ] (cplx 1)
  rw [e, hn, windU_single, Complex.ofReal_one, inv_one]

/-- The transfer operators correspond. -/
theorem U_T {τ : ℝ} (hτ : 0 < τ) (v : L2 ℤ) :
    windU τ hτ ((u1Limit τ hτ.le).T v) = (windSample τ hτ).T (windU τ hτ v) := by
  have h := Abelian.ext_single
    ((windU τ hτ).toLinearIsometry.toContinuousLinearMap.comp (u1Limit τ hτ.le).T)
    ((windSample τ hτ).T.comp (windU τ hτ).toLinearIsometry.toContinuousLinearMap) (fun m => by
      have hT : (u1Limit τ hτ.le).T (lp.single 2 m 1) =
          ((fluxWeight τ m : ℝ) : ℂ) • lp.single 2 m 1 :=
        diag_single (fun m : ℤ => Real.exp (-(τ * ((m : ℝ) ^ 2 / 2))))
          (fun i => abs_le_one (Real.exp_pos _).le (limit_le hτ.le _ (by positivity))) m 1
      show windU τ hτ ((u1Limit τ hτ.le).T (lp.single 2 m 1)) =
        (windSample τ hτ).T (windU τ hτ (lp.single 2 m 1))
      rw [hT, map_smul, windU_single, one_smul, T_fourier hτ])
  exact DFunLike.congr_fun h v

/-- Each flux probe corresponds to its Wilson-loop partner. -/
theorem U_A {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (v : L2 ℤ) :
    windU τ hτ ((u1Limit τ hτ.le).A x v) = (windSample τ hτ).A x (windU τ hτ v) := by
  have h := Abelian.ext_single
    ((windU τ hτ).toLinearIsometry.toContinuousLinearMap.comp ((u1Limit τ hτ.le).A x))
    (((windSample τ hτ).A x).comp (windU τ hτ).toLinearIsometry.toContinuousLinearMap)
    (fun m => by
      have hA : (u1Limit τ hτ.le).A x (lp.single 2 m 1) = (1/2 : ℂ) • ket m +
          (phase x / 4) • ket (m + 1) + (conj (phase x) / 4) • ket (m - 1) :=
        Abelian.probe_ket' (phase x) m
      show windU τ hτ ((u1Limit τ hτ.le).A x (lp.single 2 m 1)) =
        (windSample τ hτ).A x (windU τ hτ (lp.single 2 m 1))
      rw [hA, windU_single, one_smul, A_fourier hτ, map_add, map_add, map_smul, map_smul,
        map_smul, windU_ket, windU_ket, windU_ket])
  exact DFunLike.congr_fun h v

/-- **An exact dictionary.** The Fourier series carries the flux vacuum to the vacuum of the
winding theory and intertwines every letter of the two theories. -/
theorem dictionary {τ : ℝ} (hτ : 0 < τ) :
    Dictionary (u1Limit τ hτ.le).letters (windSample τ hτ).letters (u1Limit τ hτ.le).Ω
      (windSample τ hτ).Ω (windU τ hτ) := by
  refine ⟨U_vac hτ, fun a v => ?_⟩
  cases a with
  | none => exact U_T hτ v
  | some x =>
    show windU τ hτ ((u1Limit τ hτ.le).T ((u1Limit τ hτ.le).A x ((u1Limit τ hτ.le).T v))) =
      (windSample τ hτ).T ((windSample τ hτ).A x ((windSample τ hτ).T (windU τ hτ v)))
    rw [U_T hτ, U_A hτ, U_T hτ]

/-- **The winding theory is the continuum gauge theory.** Its tables equal those of the
continuum flux theory `u1Limit τ`. -/
theorem tables_agree {τ : ℝ} (hτ : 0 < τ) (v : List (Symbol ℝ)) :
    (windingTheory τ hτ).table v = (u1Limit τ hτ.le).table v :=
  ((dictionary hτ).responses v).symm

/-- **The area law in the winding theory.** Two Wilson-loop probes have the correlation
`1/4 + e^{-τ} cos (x - y)/8`. -/
theorem windingTheory_pair {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    (windingTheory τ hτ).table [some y, some x] =
      ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ) := by
  rw [tables_agree hτ, u1Limit_pair]

/-! ## Wilson's lattice theory converges to the winding theory -/

/-- With one spatial link, if `β → ∞` and `n/β → τ`, Wilson's tables converge to the tables of
the winding theory. -/
theorem wilson_winding {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 < τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (w : List (Symbol ℝ)) :
    Tendsto (fun k => (Abelian.wilson (β k) (hβ0 k)).table (Abelian.spread (n k) w)) l
      (𝓝 ((windingTheory τ hτ).table w)) := by
  rw [tables_agree hτ]
  exact Abelian.wilson_tendsto hβ0 hn1 hτ.le hβ hn w

section Links
open scoped Theory.EuclideanWord.Links

/-- On a spatial circle of `L` links, if `β → ∞` and `L n/β → τ`, Wilson's tables converge to
the tables of the winding theory. -/
theorem lattice_winding {ι : Type*} {l : Filter ι} {β : ι → ℝ} {L n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hL : ∀ k, 0 < L k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 < τ)
    (hβ : Tendsto β l atTop) (hLn : Tendsto (fun k => (L k : ℝ) * n k / β k) l (𝓝 τ))
    (w : List (Symbol ℝ)) :
    Tendsto (fun k => (Links.lattice (L k) (Links.links (L k)) (hβ0 k)).table
      (Abelian.spread (n k) w)) l (𝓝 ((windingTheory τ hτ).table w)) := by
  rw [tables_agree hτ]
  exact Links.lattice_tendsto hβ0 hL hn1 hτ.le hβ hLn w

end Links

end
end Theory.EuclideanWord.Winding
