import math.DoubleSeriesOps

/-!
# Calculus of formal series in two variables

Algebra only. A formal series `∑ uₘₙ tᵐ yⁿ` is an element of the commutative ring
`Formal = PowerSeries (PowerSeries ℝ)` of `DoubleSeries`. This file proves the rules for the
operators of `DoubleSeriesOps` that the regular form of the Einstein–scalar system needs:

* the coefficients of sums, of products with a constant or with `y`, and of a general product
  (`coeff₂_mul`);
* the derivative `dy` in `y` is additive, kills constants, has `dy Y = 1` and obeys the Leibniz
  rule (`dy_mul`), and `dy (Uᵏ⁺¹) = (k + 1) Uᵏ dy U`;
* the primitive `J1` satisfies `dy (J1 U) = U` and has no term without `y`;
* the weighted primitive `J2` satisfies `Y * dy (J2 U) = U - 2 * J2 U`, and
  `dy (Y ^ 2 * J2 U) = Y * U`;
* the derivative `dt` in `t` multiplies the coefficient of `tᵐ⁺¹` by `m + 1`, and it commutes
  with `dy`;
* a series is determined by its derivative in `y` and its terms without `y` (`eq_of_dy_eq`);
* `yzero`, the ring homomorphism that keeps the terms without `y`.

Nothing here concerns convergence, and no equation is solved in this file.
-/
namespace Theory.AdSSeries
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-! ## Coefficients -/

/-- Two formal series with the same coefficients are equal. -/
theorem ext₂ {U V : Formal} (h : ∀ m n, coeff₂ U m n = coeff₂ V m n) : U = V :=
  PowerSeries.ext fun m => PowerSeries.ext fun n => h m n

/-- The coefficients of a series given by its table of coefficients. -/
theorem coeff₂_mk (f : ℕ → ℕ → ℝ) (m n : ℕ) :
    coeff₂ (PowerSeries.mk fun i => PowerSeries.mk fun j => f i j) m n = f m n := by
  unfold coeff₂
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- The zero series has zero coefficients. -/
theorem coeff₂_zero (m n : ℕ) : coeff₂ (0 : Formal) m n = 0 := by
  simp only [coeff₂, map_zero]

/-- The coefficients of a sum. -/
theorem coeff₂_add (U V : Formal) (m n : ℕ) :
    coeff₂ (U + V) m n = coeff₂ U m n + coeff₂ V m n := by
  simp only [coeff₂, map_add]

/-- The coefficients of a difference. -/
theorem coeff₂_sub (U V : Formal) (m n : ℕ) :
    coeff₂ (U - V) m n = coeff₂ U m n - coeff₂ V m n := by
  simp only [coeff₂, map_sub]

/-- The coefficients of the negative. -/
theorem coeff₂_neg (U : Formal) (m n : ℕ) : coeff₂ (-U) m n = -coeff₂ U m n := by
  simp only [coeff₂, map_neg]

/-- The coefficients of a finite sum. -/
theorem coeff₂_sum {ι : Type*} (s : Finset ι) (f : ι → Formal) (m n : ℕ) :
    coeff₂ (∑ i ∈ s, f i) m n = ∑ i ∈ s, coeff₂ (f i) m n := by
  unfold coeff₂
  rw [map_sum, map_sum]

/-- The coefficients of a product: a double Cauchy product. -/
theorem coeff₂_mul (U V : Formal) (m n : ℕ) :
    coeff₂ (U * V) m n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff₂ U p.1 q.1 * coeff₂ V p.2 q.2 := by
  unfold coeff₂
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mul]

/-- The coefficient of `tᵐ yⁿ` in `W * V` only involves the coefficients of `V` in `yʲ` with
`j ≤ n`. -/
theorem coeff₂_mul_congr_right (W : Formal) {V V' : Formal} {n : ℕ}
    (h : ∀ m j, j ≤ n → coeff₂ V m j = coeff₂ V' m j) (m : ℕ) :
    coeff₂ (W * V) m n = coeff₂ (W * V') m n := by
  rw [coeff₂_mul, coeff₂_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
  have hq' : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [h p.2 q.2 (by omega)]

/-! ## Constants -/

/-- The constant `0` is the zero series. -/
theorem const_zero : const 0 = 0 := by
  simp only [const, map_zero]

/-- The constant `1` is the unit series. -/
theorem const_one : const 1 = 1 := by
  simp only [const, map_one]

/-- `const` is additive. -/
theorem const_add (c d : ℝ) : const (c + d) = const c + const d := by
  simp only [const, map_add]

/-- `const` is multiplicative. -/
theorem const_mul (c d : ℝ) : const (c * d) = const c * const d := by
  simp only [const, map_mul]

/-- `const` commutes with negation. -/
theorem const_neg (c : ℝ) : const (-c) = -const c := by
  simp only [const, map_neg]

/-- The numerals of the ring of formal series are constants. -/
theorem const_ofNat (n : ℕ) [n.AtLeastTwo] :
    const (OfNat.ofNat n : ℝ) = (OfNat.ofNat n : Formal) :=
  (congrArg (fun z : PowerSeries ℝ => (PowerSeries.C z : Formal))
    (map_ofNat (PowerSeries.C (R := ℝ)) n)).trans
    (map_ofNat (PowerSeries.C (R := PowerSeries ℝ)) n)

/-- The numeral `2` is the constant `2`. -/
theorem two_eq_const : (2 : Formal) = const 2 := (const_ofNat 2).symm

/-- The coefficients of `tᵐ` of a constant. -/
theorem coeff_const (c : ℝ) (m : ℕ) :
    PowerSeries.coeff m (const c) = if m = 0 then PowerSeries.C c else 0 := by
  unfold const
  rw [PowerSeries.coeff_C]

/-- The coefficients of a constant. -/
theorem coeff₂_const (c : ℝ) (m n : ℕ) :
    coeff₂ (const c) m n = if m = 0 ∧ n = 0 then c else 0 := by
  unfold coeff₂
  rw [coeff_const]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, PowerSeries.coeff_C]
    by_cases hn : n = 0
    · rw [ite_eq_left hn, ite_eq_left (And.intro hm hn)]
    · rw [ite_eq_right hn, ite_eq_right fun h : m = 0 ∧ n = 0 => hn h.2]
  · rw [ite_eq_right hm, map_zero, ite_eq_right fun h : m = 0 ∧ n = 0 => hm h.1]

/-- The terms without `y` of a constant. -/
theorem coeff₂_const_zero (c : ℝ) (m : ℕ) :
    coeff₂ (const c) m 0 = if m = 0 then c else 0 := by
  rw [coeff₂_const]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left (And.intro hm rfl)]
  · rw [ite_eq_right hm, ite_eq_right fun h : m = 0 ∧ 0 = 0 => hm h.1]

/-- The coefficients of `1`. -/
theorem coeff₂_one (m n : ℕ) : coeff₂ (1 : Formal) m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  rw [← const_one, coeff₂_const]

/-- Multiplying by a constant multiplies each coefficient of `tᵐ`. -/
theorem coeff_const_mul (c : ℝ) (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (const c * U) = PowerSeries.C c * PowerSeries.coeff m U := by
  unfold const
  rw [PowerSeries.coeff_C_mul]

/-- Multiplying by a constant multiplies each coefficient. -/
theorem coeff₂_const_mul (c : ℝ) (U : Formal) (m n : ℕ) :
    coeff₂ (const c * U) m n = c * coeff₂ U m n := by
  unfold coeff₂
  rw [coeff_const_mul, PowerSeries.coeff_C_mul]

/-- Multiplying by `2` doubles each coefficient of `tᵐ`. -/
theorem coeff_two_mul (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (2 * U) = 2 * PowerSeries.coeff m U := by
  rw [two_mul, two_mul, map_add]

/-! ## The variable `y` -/

/-- The series `1 - y` does not depend on `t`. -/
theorem one_sub_Y_eq_C : (1 - Y : Formal) = PowerSeries.C (1 - PowerSeries.X) := by
  unfold Y
  rw [map_sub (PowerSeries.C (R := PowerSeries ℝ)), map_one (PowerSeries.C (R := PowerSeries ℝ))]

/-- Multiplying by `1 - y` acts on each coefficient of `tᵐ`. -/
theorem coeff_one_sub_Y_mul (U : Formal) (m : ℕ) :
    PowerSeries.coeff m ((1 - Y) * U) = (1 - PowerSeries.X) * PowerSeries.coeff m U := by
  rw [one_sub_Y_eq_C, PowerSeries.coeff_C_mul]

/-- Multiplying by `y` acts on each coefficient of `tᵐ`. -/
theorem coeff_Y_mul (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (Y * U) = PowerSeries.X * PowerSeries.coeff m U := by
  unfold Y
  rw [PowerSeries.coeff_C_mul]

/-- A multiple of `y` has no terms without `y`. -/
theorem coeff₂_Y_mul_zero (U : Formal) (m : ℕ) : coeff₂ (Y * U) m 0 = 0 := by
  unfold coeff₂
  rw [coeff_Y_mul, PowerSeries.coeff_zero_X_mul]

/-- Multiplying by `y` shifts the coefficients in `y`. -/
theorem coeff₂_Y_mul_succ (U : Formal) (m n : ℕ) :
    coeff₂ (Y * U) m (n + 1) = coeff₂ U m n := by
  unfold coeff₂
  rw [coeff_Y_mul, PowerSeries.coeff_succ_X_mul]

/-- Multiplying by `yᵏ` acts on each coefficient of `tᵐ`. -/
theorem coeff_Y_pow_mul (k : ℕ) (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (Y ^ k * U) = PowerSeries.X ^ k * PowerSeries.coeff m U := by
  have h : Y ^ k = PowerSeries.C (PowerSeries.X ^ k) :=
    (map_pow (PowerSeries.C (R := PowerSeries ℝ)) PowerSeries.X k).symm
  rw [h, PowerSeries.coeff_C_mul]

/-- A multiple of `yᵏ` has no terms below `yᵏ`. -/
theorem coeff₂_Y_pow_mul_of_lt (U : Formal) (m : ℕ) {n k : ℕ} (h : n < k) :
    coeff₂ (Y ^ k * U) m n = 0 := by
  unfold coeff₂
  rw [coeff_Y_pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

/-- A series without terms free of `y` is `y` times another series. -/
theorem eq_Y_mul_of_coeff₂_zero {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) :
    U = Y * PowerSeries.mk fun i => PowerSeries.mk fun j => coeff₂ U i (j + 1) := by
  refine ext₂ fun m n => ?_
  cases n with
  | zero => rw [coeff₂_Y_mul_zero, hU]
  | succ n => rw [coeff₂_Y_mul_succ, coeff₂_mk]

/-- If `U` has no terms free of `y`, then `Uᵏ` has no terms below `yᵏ`. -/
theorem coeff₂_pow_of_lt {U : Formal} (hU : ∀ m, coeff₂ U m 0 = 0) (m : ℕ) {n k : ℕ}
    (h : n < k) : coeff₂ (U ^ k) m n = 0 := by
  have hW := eq_Y_mul_of_coeff₂_zero hU
  rw [hW, mul_pow]
  exact coeff₂_Y_pow_mul_of_lt _ m h

/-! ## The derivative in `y` -/

/-- `dy` differentiates each coefficient of `tᵐ`. -/
theorem coeff_dy (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (dy U) = PowerSeries.derivative (R := ℝ) (PowerSeries.coeff m U) := by
  unfold dy
  rw [PowerSeries.coeff_mk]

/-- The coefficients of the derivative in `y`. -/
theorem coeff₂_dy (U : Formal) (m n : ℕ) :
    coeff₂ (dy U) m n = coeff₂ U m (n + 1) * ((n : ℝ) + 1) := by
  unfold coeff₂
  rw [coeff_dy, PowerSeries.coeff_derivative]

/-- The derivative in `y` of zero is zero. -/
theorem dy_zero : dy 0 = 0 := by
  refine PowerSeries.ext fun m => ?_
  simp only [coeff_dy, map_zero]

/-- `dy` is additive. -/
theorem dy_add (U V : Formal) : dy (U + V) = dy U + dy V := by
  refine PowerSeries.ext fun m => ?_
  simp only [coeff_dy, map_add]

/-- `dy` commutes with negation. -/
theorem dy_neg (U : Formal) : dy (-U) = -dy U := by
  refine PowerSeries.ext fun m => ?_
  simp only [coeff_dy, map_neg]

/-- The derivative in `y` of a difference. -/
theorem dy_sub (U V : Formal) : dy (U - V) = dy U - dy V := by
  refine PowerSeries.ext fun m => ?_
  simp only [coeff_dy, map_sub]

/-- The Leibniz rule for power series in one variable, written with products. -/
theorem derivative_mul (f h : PowerSeries ℝ) :
    PowerSeries.derivative (R := ℝ) (f * h) =
      PowerSeries.derivative (R := ℝ) f * h + f * PowerSeries.derivative (R := ℝ) h := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The Leibniz rule for the derivative in `y`. -/
theorem dy_mul (U V : Formal) : dy (U * V) = dy U * V + U * dy V := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_dy, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_dy, coeff_dy, derivative_mul]

/-- Constants have zero derivative in `y`. -/
theorem dy_const (c : ℝ) : dy (const c) = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_dy, coeff_const, map_zero]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, PowerSeries.derivative_C]
  · rw [ite_eq_right hm, map_zero]

/-- The derivative in `y` of `1` is zero. -/
theorem dy_one : dy 1 = 0 := by
  rw [← const_one, dy_const]

/-- The derivative in `y` of `2` is zero. -/
theorem dy_two : dy 2 = 0 := by
  rw [two_eq_const, dy_const]

/-- The derivative of `y` in `y` is `1`. -/
theorem dy_Y : dy Y = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_dy, PowerSeries.coeff_one]
  unfold Y
  rw [PowerSeries.coeff_C]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left hm, PowerSeries.derivative_X]
  · rw [ite_eq_right hm, ite_eq_right hm, map_zero]

/-- A constant factor can be taken out of `dy`. -/
theorem dy_const_mul (c : ℝ) (U : Formal) : dy (const c * U) = const c * dy U := by
  rw [dy_mul, dy_const, zero_mul, zero_add]

/-- The derivative in `y` of a square. -/
theorem dy_sq (U : Formal) : dy (U ^ 2) = 2 * U * dy U := by
  rw [sq, dy_mul]
  ring

/-- The power rule. -/
theorem dy_pow_succ (U : Formal) (k : ℕ) :
    dy (U ^ (k + 1)) = const ((k : ℝ) + 1) * U ^ k * dy U := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Nat.cast_zero, zero_add, const_one, one_mul, one_mul]
  | succ k ih =>
    have h : const (((k + 1 : ℕ) : ℝ) + 1) = const ((k : ℝ) + 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, const_add, const_one]
    rw [pow_succ, dy_mul, ih, h]
    ring

/-- A series is determined by its derivative in `y` and its terms without `y`. -/
theorem eq_of_dy_eq {U V : Formal} (h : dy U = dy V) (h0 : ∀ m, coeff₂ U m 0 = coeff₂ V m 0) :
    U = V := by
  refine ext₂ fun m n => ?_
  cases n with
  | zero => exact h0 m
  | succ n =>
    have h1 : coeff₂ (dy U) m n = coeff₂ (dy V) m n := by rw [h]
    rw [coeff₂_dy, coeff₂_dy] at h1
    exact mul_right_cancel₀ (by positivity) h1

/-! ## The two integral operators -/

/-- The coefficients of `J1 U`. -/
theorem coeff₂_J1 (U : Formal) (m n : ℕ) :
    coeff₂ (J1 U) m n = if n = 0 then 0 else coeff₂ U m (n - 1) / (n : ℝ) := by
  unfold J1
  rw [coeff₂_mk]

/-- `J1 U` has no terms without `y`. -/
theorem coeff₂_J1_zero (U : Formal) (m : ℕ) : coeff₂ (J1 U) m 0 = 0 := by
  rw [coeff₂_J1, ite_eq_left rfl]

/-- `J1` moves the coefficient of `yⁿ` to `yⁿ⁺¹` and divides it by `n + 1`. -/
theorem coeff₂_J1_succ (U : Formal) (m n : ℕ) :
    coeff₂ (J1 U) m (n + 1) = coeff₂ U m n / ((n : ℝ) + 1) := by
  rw [coeff₂_J1, ite_eq_right (by omega : ¬(n + 1 = 0)), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]

/-- `J2` divides the coefficient of `yⁿ` by `n + 2`. -/
theorem coeff₂_J2 (U : Formal) (m n : ℕ) :
    coeff₂ (J2 U) m n = coeff₂ U m n / ((n : ℝ) + 2) := by
  unfold J2
  rw [coeff₂_mk]

/-- `J1 U` is a primitive of `U` in `y`. -/
theorem dy_J1 (U : Formal) : dy (J1 U) = U := by
  refine ext₂ fun m n => ?_
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [coeff₂_dy, coeff₂_J1_succ, div_mul_cancel₀ _ h]

/-- The arithmetic behind `Y_mul_dy_J2`. -/
theorem J2_arith (u x : ℝ) (hx : x + 2 ≠ 0) : u / (x + 2) * x = u - 2 * (u / (x + 2)) := by
  have h : u / (x + 2) * (x + 2) = u := div_mul_cancel₀ u hx
  linear_combination h

/-- The equation that characterises `J2`: `y ∂_y (J2 U) + 2 J2 U = U`. -/
theorem Y_mul_dy_J2 (U : Formal) : Y * dy (J2 U) = U - 2 * J2 U := by
  refine ext₂ fun m n => ?_
  rw [coeff₂_sub, two_eq_const, coeff₂_const_mul, coeff₂_J2]
  cases n with
  | zero =>
    rw [coeff₂_Y_mul_zero, Nat.cast_zero, zero_add]
    ring
  | succ n =>
    rw [coeff₂_Y_mul_succ, coeff₂_dy, coeff₂_J2, Nat.cast_add, Nat.cast_one]
    exact J2_arith _ _ (by positivity)

/-- `y² J2 U` is a primitive of `y U` in `y`: this is `J2 U = y⁻² ∫₀^y η U dη`. -/
theorem dy_Y_sq_mul_J2 (U : Formal) : dy (Y ^ 2 * J2 U) = Y * U := by
  have h := Y_mul_dy_J2 U
  rw [dy_mul, dy_sq, dy_Y]
  linear_combination Y * h

/-! ## The derivative in `t` -/

/-- The coefficient of `tᵐ` of the derivative in `t`. -/
theorem coeff_dt (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (dt U) =
      PowerSeries.C ((m : ℝ) + 1) * PowerSeries.coeff (m + 1) U := by
  unfold dt
  rw [PowerSeries.coeff_derivative, map_add, map_natCast, map_one]
  exact mul_comm _ _

/-- The coefficients of the derivative in `t`. -/
theorem coeff₂_dt (U : Formal) (m n : ℕ) :
    coeff₂ (dt U) m n = ((m : ℝ) + 1) * coeff₂ U (m + 1) n := by
  unfold coeff₂
  rw [coeff_dt, PowerSeries.coeff_C_mul]

/-- The two formal derivatives commute. -/
theorem dy_dt (U : Formal) : dy (dt U) = dt (dy U) := by
  refine ext₂ fun m n => ?_
  rw [coeff₂_dy, coeff₂_dt, coeff₂_dt, coeff₂_dy]
  ring

/-! ## The terms without `y` -/

/-- The part of a formal series without `y`, namely `∑ uₘ₀ tᵐ`, as a ring homomorphism. -/
def yzero : Formal →+* PowerSeries ℝ := PowerSeries.map PowerSeries.constantCoeff

/-- The coefficients of the part without `y`. -/
theorem coeff_yzero (U : Formal) (m : ℕ) : PowerSeries.coeff m (yzero U) = coeff₂ U m 0 := by
  unfold yzero coeff₂
  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The series `y` has no part without `y`. -/
theorem yzero_Y : yzero Y = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_yzero, map_zero, ← mul_one Y, coeff₂_Y_mul_zero]

/-- `J1 U` has no part without `y`. -/
theorem yzero_J1 (U : Formal) : yzero (J1 U) = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_yzero, map_zero, coeff₂_J1_zero]

end
end Theory.AdSSeries
