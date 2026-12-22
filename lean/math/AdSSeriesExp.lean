import math.AdSSeriesAlgebra

/-!
# The exponential of a formal series without terms free of `y`

`DoubleSeriesOps.exp U` is defined coefficient by coefficient: its coefficient of `tᵐ yⁿ` is that
of the partial sum `∑_{k ≤ n} Uᵏ/k!`. This file proves, for a formal series `U` in two variables
all of whose terms contain `y` (`coeff₂ U m 0 = 0` for all `m`):

* the coefficient of `yⁿ` in `∑_{k ≤ K} Uᵏ/k!` does not depend on `K ≥ n`
  (`coeff₂_expSum_of_le`), because `Uᵏ` has no terms below `yᵏ`;
* the coefficient of `yⁿ` in `exp U` is that of `∑_{k ≤ K} Uᵏ/k!` for any `K ≥ n`
  (`coeff₂_exp_of_le`, `coeff₂_exp_eq_sum`);
* `dy (exp U) = dy U * exp U` (`dy_exp`);
* `exp U * exp (-U) = 1` (`exp_mul_exp_neg`).

Without any hypothesis, the terms of `exp U` without `y` are those of `1` (`coeff₂_exp_zero`).

Algebra only: nothing is said about convergence. For a series with a term free of `y` the
definition of `exp` is not the exponential, and the two main statements are not claimed.
-/
namespace Theory.AdSSeries
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-- The partial sum `∑_{k ≤ K} Uᵏ/k!` of the exponential series. -/
def expSum (U : Formal) (K : ℕ) : Formal :=
  ∑ k ∈ Finset.range (K + 1), const ((k.factorial : ℝ)⁻¹) * U ^ k

/-- By definition, the coefficient of `yⁿ` in `exp U` is that of the partial sum up to `k = n`. -/
theorem coeff₂_exp (U : Formal) (m n : ℕ) : coeff₂ (exp U) m n = coeff₂ (expSum U n) m n := by
  unfold exp expSum
  rw [coeff₂_mk]

/-- The partial sum with `K = 0` is `1`. -/
theorem expSum_zero (U : Formal) : expSum U 0 = 1 := by
  unfold expSum
  rw [zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, const_one,
    pow_zero, mul_one]

/-- The next partial sum adds the term `Uᴷ⁺¹/(K+1)!`. -/
theorem expSum_succ (U : Formal) (K : ℕ) :
    expSum U (K + 1) = expSum U K + const (((K + 1).factorial : ℝ)⁻¹) * U ^ (K + 1) := by
  unfold expSum
  rw [Finset.sum_range_succ]

/-- If `U` has no terms free of `y`, the coefficient of `yⁿ` in the partial sums of the
exponential series is the same for all `K ≥ n`. -/
theorem coeff₂_expSum_of_le {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) (m : ℕ) {n K : ℕ}
    (h : n ≤ K) : coeff₂ (expSum U K) m n = coeff₂ (expSum U n) m n := by
  induction K, h using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [expSum_succ, coeff₂_add, coeff₂_const_mul,
      coeff₂_pow_of_lt hU m (show n < K + 1 by omega), mul_zero, add_zero, ih]

/-- If `U` has no terms free of `y`, the coefficient of `yⁿ` in `exp U` is that of any partial
sum `∑_{k ≤ K} Uᵏ/k!` with `K ≥ n`. -/
theorem coeff₂_exp_of_le {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) (m : ℕ) {n K : ℕ}
    (h : n ≤ K) : coeff₂ (exp U) m n = coeff₂ (expSum U K) m n := by
  rw [coeff₂_exp, coeff₂_expSum_of_le hU m h]

/-- If `U` has no terms free of `y`, the coefficient of `tᵐ yⁿ` in `exp U` is the finite sum of
the coefficients of `Uᵏ/k!` over `k ≤ K`, for any `K ≥ n`. -/
theorem coeff₂_exp_eq_sum {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) (m : ℕ) {n K : ℕ}
    (h : n ≤ K) : coeff₂ (exp U) m n =
      ∑ k ∈ Finset.range (K + 1), (k.factorial : ℝ)⁻¹ * coeff₂ (U ^ k) m n := by
  rw [coeff₂_exp_of_le hU m h]
  unfold expSum
  rw [coeff₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff₂_const_mul]

/-- The identity `(k + 1) / (k + 1)! = 1 / k!`. -/
theorem inv_factorial_succ_mul (k : ℕ) :
    ((k + 1).factorial : ℝ)⁻¹ * ((k : ℝ) + 1) = (k.factorial : ℝ)⁻¹ := by
  have h : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_comm,
    ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The derivative in `y` of one term of the exponential series. -/
theorem dy_exp_term (U : Formal) (k : ℕ) :
    dy (const (((k + 1).factorial : ℝ)⁻¹) * U ^ (k + 1)) =
      dy U * (const ((k.factorial : ℝ)⁻¹) * U ^ k) := by
  rw [dy_const_mul, dy_pow_succ, ← inv_factorial_succ_mul k, const_mul]
  ring

/-- The derivative in `y` of a partial sum is `dy U` times the previous partial sum. -/
theorem dy_expSum_succ (U : Formal) (K : ℕ) : dy (expSum U (K + 1)) = dy U * expSum U K := by
  induction K with
  | zero =>
    rw [expSum_succ, dy_add, dy_exp_term, expSum_zero, dy_one, zero_add, Nat.factorial_zero,
      Nat.cast_one, inv_one, const_one, pow_zero, mul_one]
  | succ K ih =>
    rw [expSum_succ, dy_add, ih, dy_exp_term, expSum_succ U K, mul_add]

/-- `∂_y e^U = (∂_y U) e^U` when `U` has no terms free of `y`. -/
theorem dy_exp {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) : dy (exp U) = dy U * exp U := by
  refine ext₂ fun m n => ?_
  rw [coeff₂_dy, coeff₂_exp, ← coeff₂_dy, dy_expSum_succ]
  exact coeff₂_mul_congr_right (dy U) (fun i j hj => (coeff₂_exp_of_le hU i hj).symm) m

/-- The terms of `exp U` without `y` are those of `1`. -/
theorem coeff₂_exp_zero (U : Formal) (m : ℕ) :
    coeff₂ (exp U) m 0 = if m = 0 then 1 else 0 := by
  rw [coeff₂_exp, expSum_zero, ← const_one, coeff₂_const_zero]

/-- The part of `exp U` without `y` is `1`. -/
theorem yzero_exp (U : Formal) : yzero (exp U) = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_yzero, coeff₂_exp_zero, PowerSeries.coeff_one]

/-- `e^U e^{-U} = 1` when `U` has no terms free of `y`. -/
theorem exp_mul_exp_neg {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) : exp U * exp (-U) = 1 := by
  have hU' : ∀ m, coeff₂ (-U) m 0 = 0 := fun m => by rw [coeff₂_neg, hU, neg_zero]
  refine eq_of_dy_eq ?_ fun m => ?_
  · rw [dy_mul, dy_exp hU, dy_exp hU', dy_neg, dy_one]
    ring
  · rw [← coeff_yzero, ← coeff_yzero, map_mul yzero, yzero_exp, yzero_exp, mul_one,
      map_one yzero]

end
end Theory.AdSSeries
