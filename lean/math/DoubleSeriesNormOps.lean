import math.DoubleSeriesNorm
import math.DoubleSeriesTameWeights

/-!
# Weighted norms of the operators on formal double series

The norm is `nrm ρ m U = ∑ₙ |uₘₙ| ρⁿ`, in `[0, ∞]`. This file computes the coefficients of the
operators of `math.DoubleSeriesOps` and bounds their norms:

* `nrm_J1_le`: the primitive `J1` costs one factor `ρ`;
* `nrm_J2_le`: the operator `J2` costs the factor `1/2`;
* `nrm_dy_le` (Nagumo's lemma): `nrm ρ m (dy U) ≤ h⁻¹ · nrm (ρ + h) m U` for `h > 0`. One
  derivative in `y` is paid for by a larger radius;
* `nrm_exp_le`: `nrm ρ m (exp U) ≤ ∑ₖ nrm ρ m (Uᵏ) / k!`.

The bound for `exp` holds for every `U`. That `exp U` is the exponential series is only true for
`U` without constant term in `y`, and is not used here. The file also records the coefficients of
the derivative in `t` and that numerals are constants.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

/-! ## Constants -/

theorem const_zero : const 0 = 0 := by
  rw [const, map_zero, map_zero]

theorem const_one : const 1 = 1 := by
  rw [const, map_one, map_one]

theorem const_natCast (n : ℕ) : const (n : ℝ) = (n : Formal) := by
  rw [const, map_natCast, map_natCast]

theorem const_ofNat (n : ℕ) [n.AtLeastTwo] : const (OfNat.ofNat n) = (OfNat.ofNat n : Formal) := by
  rw [const, map_ofNat, map_ofNat]

/-! ## Coefficients of the operators -/

theorem coeff₂_J1 (U : Formal) (m n : ℕ) :
    coeff₂ (J1 U) m n = if n = 0 then 0 else coeff₂ U m (n - 1) / (n : ℝ) :=
  coeff₂_mk _ m n

theorem coeff₂_J1_zero (U : Formal) (m : ℕ) : coeff₂ (J1 U) m 0 = 0 := by
  rw [coeff₂_J1, ite_eq_left rfl]

theorem coeff₂_J1_succ (U : Formal) (m n : ℕ) :
    coeff₂ (J1 U) m (n + 1) = coeff₂ U m n / ((n : ℝ) + 1) := by
  rw [coeff₂_J1, ite_eq_right (Nat.add_one_ne_zero n), Nat.add_sub_cancel, Nat.cast_add_one]

theorem coeff₂_J2 (U : Formal) (m n : ℕ) :
    coeff₂ (J2 U) m n = coeff₂ U m n / ((n : ℝ) + 2) :=
  coeff₂_mk _ m n

/-- The coefficient of `tᵐ` in the derivative in `y`. -/
theorem coeff_dy (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (dy U) = PowerSeries.derivative (R := ℝ) (PowerSeries.coeff m U) :=
  PowerSeries.coeff_mk m _

theorem coeff₂_dy (U : Formal) (m n : ℕ) :
    coeff₂ (dy U) m n = coeff₂ U m (n + 1) * ((n : ℝ) + 1) := by
  unfold coeff₂
  rw [coeff_dy, PowerSeries.coeff_derivative]

/-- The coefficient of `tᵐ` in the derivative in `t`. -/
theorem coeff_dt (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (dt U) =
      PowerSeries.C ((m : ℝ) + 1) * PowerSeries.coeff (m + 1) U := by
  rw [dt, PowerSeries.coeff_derivative, map_add, map_natCast, map_one, mul_comm]

theorem coeff₂_dt (U : Formal) (m n : ℕ) :
    coeff₂ (dt U) m n = coeff₂ U (m + 1) n * ((m : ℝ) + 1) := by
  unfold coeff₂
  rw [coeff_dt, PowerSeries.coeff_C_mul, mul_comm]

/-- The coefficients of the exponential: only the powers `k ≤ n` enter the coefficient of
`yⁿ`. -/
theorem coeff₂_exp (U : Formal) (m n : ℕ) :
    coeff₂ (exp U) m n =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * coeff₂ (U ^ k) m n := by
  have h : coeff₂ (exp U) m n =
      coeff₂ (∑ k ∈ Finset.range (n + 1), const ((k.factorial : ℝ)⁻¹) * U ^ k) m n :=
    coeff₂_mk _ m n
  rw [h, coeff₂_sum]
  exact Finset.sum_congr rfl fun k _ => coeff₂_const_mul _ _ m n

/-! ## The integral operators -/

/-- The primitive in `y` costs one factor `ρ`. -/
theorem nrm_J1_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U : Formal) :
    nrm ρ m (J1 U) ≤ ENNReal.ofReal ρ * nrm ρ m U := by
  have h0 : ENNReal.ofReal (|coeff₂ (J1 U) m 0| * ρ ^ 0) = 0 := by
    rw [coeff₂_J1_zero, abs_zero, zero_mul, ENNReal.ofReal_zero]
  have h1 : ∀ n : ℕ, ENNReal.ofReal (|coeff₂ (J1 U) m (n + 1)| * ρ ^ (n + 1)) ≤
      ENNReal.ofReal ρ * ENNReal.ofReal (|coeff₂ U m n| * ρ ^ n) := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hu : 0 ≤ ρ * (|coeff₂ U m n| * ρ ^ n) :=
      mul_nonneg hρ (mul_nonneg (abs_nonneg _) (pow_nonneg hρ n))
    have e : |coeff₂ U m n| / ((n : ℝ) + 1) * ρ ^ (n + 1) =
        ρ * (|coeff₂ U m n| * ρ ^ n) / ((n : ℝ) + 1) := by ring
    rw [← ENNReal.ofReal_mul hρ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [coeff₂_J1_succ, abs_div, abs_of_pos hn, e]
    exact div_le_self hu (by linarith)
  calc nrm ρ m (J1 U)
      = ENNReal.ofReal (|coeff₂ (J1 U) m 0| * ρ ^ 0) +
          ∑' n : ℕ, ENNReal.ofReal (|coeff₂ (J1 U) m (n + 1)| * ρ ^ (n + 1)) :=
        tsum_eq_zero_add' ENNReal.summable
    _ = ∑' n : ℕ, ENNReal.ofReal (|coeff₂ (J1 U) m (n + 1)| * ρ ^ (n + 1)) := by
        rw [h0, zero_add]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ρ * ENNReal.ofReal (|coeff₂ U m n| * ρ ^ n) :=
        ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal ρ * nrm ρ m U := ENNReal.tsum_mul_left

/-- The operator `J2` costs the factor `1/2`. -/
theorem nrm_J2_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U : Formal) :
    nrm ρ m (J2 U) ≤ ENNReal.ofReal (1 / 2) * nrm ρ m U := by
  refine nrm_le_mul_of_forall (by norm_num) fun n => ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hu : 0 ≤ |coeff₂ U m n| * ρ ^ n := mul_nonneg (abs_nonneg _) (pow_nonneg hρ n)
  have e : |coeff₂ U m n| / ((n : ℝ) + 2) * ρ ^ n =
      |coeff₂ U m n| * ρ ^ n / ((n : ℝ) + 2) := by ring
  have e' : 1 / 2 * (|coeff₂ U m n| * ρ ^ n) = |coeff₂ U m n| * ρ ^ n / 2 := by ring
  rw [coeff₂_J2, abs_div, abs_of_pos h2, e, e']
  exact div_le_div_of_nonneg_left hu (by norm_num) (by linarith)

/-! ## Nagumo's lemma -/

/-- Nagumo's lemma. The norm of the derivative in `y` at radius `ρ` is at most `1/h` times the
norm at the larger radius `ρ + h`. -/
theorem nrm_dy_le {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (m : ℕ) (U : Formal) :
    nrm ρ m (dy U) ≤ ENNReal.ofReal h⁻¹ * nrm (ρ + h) m U := by
  have h1 : ∀ n : ℕ, ENNReal.ofReal (|coeff₂ (dy U) m n| * ρ ^ n) ≤
      ENNReal.ofReal h⁻¹ * ENNReal.ofReal (|coeff₂ U m (n + 1)| * (ρ + h) ^ (n + 1)) := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hp := pow_succ_add_le hρ hh.le n
    have hp0 : 0 ≤ ρ ^ (n + 1) := pow_nonneg hρ _
    have hp1 : ((n : ℝ) + 1) * ρ ^ n * h ≤ (ρ + h) ^ (n + 1) := by linarith
    have e2 : h⁻¹ * (|coeff₂ U m (n + 1)| * (((n : ℝ) + 1) * ρ ^ n * h)) =
        |coeff₂ U m (n + 1)| * ((n : ℝ) + 1) * ρ ^ n * (h⁻¹ * h) := by ring
    have e1 : |coeff₂ U m (n + 1)| * ((n : ℝ) + 1) * ρ ^ n =
        h⁻¹ * (|coeff₂ U m (n + 1)| * (((n : ℝ) + 1) * ρ ^ n * h)) := by
      rw [e2, inv_mul_cancel₀ hh.ne', mul_one]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [coeff₂_dy, abs_mul, abs_of_nonneg hn, e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
      (inv_nonneg.mpr hh.le)
  calc nrm ρ m (dy U)
      ≤ ∑' n : ℕ, ENNReal.ofReal h⁻¹ *
          ENNReal.ofReal (|coeff₂ U m (n + 1)| * (ρ + h) ^ (n + 1)) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal h⁻¹ *
          ∑' n : ℕ, ENNReal.ofReal (|coeff₂ U m (n + 1)| * (ρ + h) ^ (n + 1)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal h⁻¹ * nrm (ρ + h) m U :=
        mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective (1 : ℕ))
          fun n => ENNReal.ofReal (|coeff₂ U m n| * (ρ + h) ^ n))

/-! ## The exponential -/

/-- The norm of the exponential is at most the exponential series of the norms of the powers. -/
theorem nrm_exp_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U : Formal) :
    nrm ρ m (exp U) ≤ ∑' k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) * nrm ρ m (U ^ k) := by
  have h1 : ∀ n : ℕ, ENNReal.ofReal (|coeff₂ (exp U) m n| * ρ ^ n) ≤
      ∑' k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
        ENNReal.ofReal (|coeff₂ (U ^ k) m n| * ρ ^ n) := by
    intro n
    have hk : ∀ k : ℕ, (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := fun k =>
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 : |coeff₂ (exp U) m n| * ρ ^ n ≤
        ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℝ)⁻¹ * (|coeff₂ (U ^ k) m n| * ρ ^ n) := by
      calc |coeff₂ (exp U) m n| * ρ ^ n
          = |∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * coeff₂ (U ^ k) m n| * ρ ^ n := by
            rw [coeff₂_exp]
        _ ≤ (∑ k ∈ Finset.range (n + 1), |(k.factorial : ℝ)⁻¹ * coeff₂ (U ^ k) m n|) * ρ ^ n :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hρ n)
        _ = ∑ k ∈ Finset.range (n + 1),
              (k.factorial : ℝ)⁻¹ * (|coeff₂ (U ^ k) m n| * ρ ^ n) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hk k), mul_assoc]
    calc ENNReal.ofReal (|coeff₂ (exp U) m n| * ρ ^ n)
        ≤ ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
            (k.factorial : ℝ)⁻¹ * (|coeff₂ (U ^ k) m n| * ρ ^ n)) := ENNReal.ofReal_le_ofReal h2
      _ = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal
            ((k.factorial : ℝ)⁻¹ * (|coeff₂ (U ^ k) m n| * ρ ^ n)) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (hk k) (mul_nonneg (abs_nonneg _) (pow_nonneg hρ n))
      _ = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
            ENNReal.ofReal (|coeff₂ (U ^ k) m n| * ρ ^ n) :=
          Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hk k)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
            ENNReal.ofReal (|coeff₂ (U ^ k) m n| * ρ ^ n) := ENNReal.sum_le_tsum _
  calc nrm ρ m (exp U)
      ≤ ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
          ENNReal.ofReal (|coeff₂ (U ^ k) m n| * ρ ^ n) := ENNReal.tsum_le_tsum h1
    _ = ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
          ENNReal.ofReal (|coeff₂ (U ^ k) m n| * ρ ^ n) := ENNReal.tsum_comm
    _ = ∑' k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) * nrm ρ m (U ^ k) :=
        tsum_congr fun k => ENNReal.tsum_mul_left

end
end Theory.DoubleSeries
