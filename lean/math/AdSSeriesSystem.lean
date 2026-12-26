import math.AdSSeriesExp

/-!
# The regular Einstein–scalar system for formal series: metric functions and constraints

`AdSRegularSystem` writes the spherically symmetric Einstein–scalar system of U32 in the variable
`y = sin² x`, for a scalar `cos⁴ x · Ψ` and a velocity `cos⁴ x · X`. This file sets up the same
system for formal power series `Ψ χ` in `t` and `y` (`χ` plays the role of `X`), and solves the two
constraint equations by explicit formulas. For arbitrary formal series `Ψ χ` it defines

* `g Ψ = (1 - y) ∂_y Ψ - 2 Ψ`,
* the energy density `e = (1 - y)³ (4 y g² + (1 - y) χ²)`,
* `δ = -½ ∫₀^y e`, and the formal `P = e^{-δ}`, `Q = e^{δ}`,
* the speed `a = P - (1 - y)² y J2(kt)` with `kt = ½ P (1 - y) (4 y g² + (1 - y) χ²)`,
* the metric function `A = a Q` and the mass `Mm = y Q J2(kt)`,

and proves, with no hypothesis on `Ψ χ`:

* (F3) `2 ∂_y δ = -e`, and `δ` has no terms free of `y` (`two_mul_dy_δ`, `coeff₂_δ_zero`);
* (F4) `2 ∂_y P = e P`, the terms of `P` free of `y` are those of `1`, and `P Q = 1`
  (`two_mul_dy_P`, `coeff₂_P_zero`, `P_mul_Q`), and likewise `2 ∂_y Q = -e Q` (`two_mul_dy_Q`);
* (Fa) `∂_y a = (1 - y)(1 + y) J2(kt)` (`dy_a`);
* (F5) the constraint `2 y (1 - y) ∂_y A = 2 (1 + y)(1 - A) - y (1 - y) A e` (`A_equation`),
  also divided by `2` as in `AdSRegularSystem` (`A_equation_half`, and `dy_δ` for (F3));
* (F6) the terms of `A` free of `y` are those of `1`, `1 - A = (1 - y)² Mm`, and `a = A P`
  (`coeff₂_A_zero`, `one_sub_A`, `a_eq_A_mul_P`);
* `∂_y g = (1 - y) ∂_y² Ψ - 3 ∂_y Ψ` (`dy_g`), and `g` commutes with `∂_t` (`dt_g`).

These are identities between formal power series. Nothing is said here about convergence, and
the evolution equations for `Ψ` and `χ` are not solved in this file (see `AdSSeriesSolution`).
-/
namespace Theory.AdSSeries
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-! ## Definitions -/

/-- `g = (1 - y) ∂_y Ψ - 2 Ψ`. The radial derivative of the scalar is `2 sin x cos³ x · g`. -/
def g (Ψ : Formal) : Formal := (1 - Y) * dy Ψ - 2 * Ψ

/-- The quadratic form `4 y g² + (1 - y) χ²`. -/
def quad (Ψ χ : Formal) : Formal := 4 * Y * (g Ψ) ^ 2 + (1 - Y) * χ ^ 2

/-- The energy density `e = (1 - y)³ (4 y g² + (1 - y) χ²)`. -/
def e (Ψ χ : Formal) : Formal := (1 - Y) ^ 3 * quad Ψ χ

/-- The metric function `δ = -½ ∫₀^y e`. -/
def δ (Ψ χ : Formal) : Formal := const (-1 / 2) * J1 (e Ψ χ)

/-- The formal `e^{-δ}`. -/
def P (Ψ χ : Formal) : Formal := exp (-(δ Ψ χ))

/-- The formal `e^{δ}`. -/
def Q (Ψ χ : Formal) : Formal := exp (δ Ψ χ)

/-- The integrand `½ e^{-δ} (1 - y) (4 y g² + (1 - y) χ²)` of the mass integral. -/
def kt (Ψ χ : Formal) : Formal := const (1 / 2) * P Ψ χ * (1 - Y) * quad Ψ χ

/-- The coordinate speed of light `A e^{-δ}`. -/
def a (Ψ χ : Formal) : Formal := P Ψ χ - (1 - Y) ^ 2 * Y * J2 (kt Ψ χ)

/-- The mass function, normalised so that `1 - A = (1 - y)² Mm`. -/
def Mm (Ψ χ : Formal) : Formal := Y * Q Ψ χ * J2 (kt Ψ χ)

/-- The metric function `A`. -/
def A (Ψ χ : Formal) : Formal := a Ψ χ * Q Ψ χ

/-! ## The function `g` -/

/-- `g` vanishes at the zero series. -/
theorem g_zero : g 0 = 0 := by
  unfold g
  rw [dy_zero, mul_zero, mul_zero, sub_zero]

/-- `∂_y g = (1 - y) ∂_y² Ψ - 3 ∂_y Ψ`. -/
theorem dy_g (Ψ : Formal) : dy (g Ψ) = (1 - Y) * dy (dy Ψ) - 3 * dy Ψ := by
  unfold g
  rw [dy_sub, dy_mul, dy_mul, dy_sub, dy_one, dy_Y, dy_two]
  ring

/-- The terms of `g` free of `y`. -/
theorem coeff₂_g_zero (Ψ : Formal) (m : ℕ) :
    coeff₂ (g Ψ) m 0 = coeff₂ Ψ m 1 - 2 * coeff₂ Ψ m 0 := by
  have h : (1 - Y) * dy Ψ = dy Ψ - Y * dy Ψ := by ring
  unfold g
  rw [coeff₂_sub, h, coeff₂_sub, coeff₂_Y_mul_zero, sub_zero, coeff₂_dy, two_eq_const,
    coeff₂_const_mul, Nat.cast_zero, zero_add, zero_add, mul_one]

/-- The coefficients of `g`. -/
theorem coeff₂_g (Ψ : Formal) (m n : ℕ) :
    coeff₂ (g Ψ) m n = ((n : ℝ) + 1) * coeff₂ Ψ m (n + 1) - ((n : ℝ) + 2) * coeff₂ Ψ m n := by
  have h : (1 - Y) * dy Ψ = dy Ψ - Y * dy Ψ := by ring
  unfold g
  rw [coeff₂_sub, h, coeff₂_sub, coeff₂_dy, two_eq_const, coeff₂_const_mul]
  cases n with
  | zero =>
    rw [coeff₂_Y_mul_zero, Nat.cast_zero]
    ring
  | succ n =>
    rw [coeff₂_Y_mul_succ, coeff₂_dy, Nat.cast_add, Nat.cast_one]
    ring

/-- `g` acts on each coefficient of `tᵐ` separately. -/
theorem coeff_g (Ψ : Formal) (m : ℕ) : PowerSeries.coeff m (g Ψ) =
    (1 - PowerSeries.X) * PowerSeries.derivative (R := ℝ) (PowerSeries.coeff m Ψ) -
      2 * PowerSeries.coeff m Ψ := by
  unfold g
  rw [map_sub, coeff_one_sub_Y_mul, coeff_dy, coeff_two_mul]

/-- `g` commutes with the derivative in `t`. -/
theorem dt_g (Ψ : Formal) : dt (g Ψ) = g (dt Ψ) := by
  refine ext₂ fun m n => ?_
  rw [coeff₂_dt, coeff₂_g, coeff₂_g, coeff₂_dt, coeff₂_dt]
  ring

/-! ## The function `δ` and its exponentials: (F3) and (F4) -/

/-- (F3) `δ` has no terms free of `y`: it vanishes at the centre `y = 0`. -/
theorem coeff₂_δ_zero (Ψ χ : Formal) (m : ℕ) : coeff₂ (δ Ψ χ) m 0 = 0 := by
  unfold δ
  rw [coeff₂_const_mul, coeff₂_J1_zero, mul_zero]

/-- The product of `2` and the constant `-1/2` is `-1`. -/
theorem two_mul_const_neg_half : (2 : Formal) * const (-1 / 2) = -1 := by
  have h2 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
  rw [two_eq_const, ← const_mul, h2, const_neg, const_one]

/-- (F3) without the factor `2`: `∂_y δ = -e/2`. -/
theorem dy_δ (Ψ χ : Formal) : dy (δ Ψ χ) = const (-1 / 2) * e Ψ χ := by
  unfold δ
  rw [dy_const_mul, dy_J1]

/-- (F3) The constraint `2 ∂_y δ = -e`. -/
theorem two_mul_dy_δ (Ψ χ : Formal) : 2 * dy (δ Ψ χ) = -(e Ψ χ) := by
  rw [dy_δ, ← mul_assoc, two_mul_const_neg_half, neg_one_mul]

/-- The product of the constant `1/2` and `2` is `1`. -/
theorem const_half_mul_two : const (1 / 2) * 2 = 1 := by
  have h2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [two_eq_const, ← const_mul, h2, const_one]

/-- `-δ` has no terms free of `y`. -/
theorem coeff₂_neg_δ_zero (Ψ χ : Formal) (m : ℕ) : coeff₂ (-(δ Ψ χ)) m 0 = 0 := by
  rw [coeff₂_neg, coeff₂_δ_zero, neg_zero]

/-- The derivative of `P = e^{-δ}` in `y`. -/
theorem dy_P (Ψ χ : Formal) : dy (P Ψ χ) = -dy (δ Ψ χ) * P Ψ χ := by
  have h : dy (P Ψ χ) = dy (-(δ Ψ χ)) * P Ψ χ := dy_exp (coeff₂_neg_δ_zero Ψ χ)
  rw [h, dy_neg]

/-- The derivative of `Q = e^{δ}` in `y`. -/
theorem dy_Q (Ψ χ : Formal) : dy (Q Ψ χ) = dy (δ Ψ χ) * Q Ψ χ :=
  dy_exp (coeff₂_δ_zero Ψ χ)

/-- (F4) `2 ∂_y P = e P`. -/
theorem two_mul_dy_P (Ψ χ : Formal) : 2 * dy (P Ψ χ) = e Ψ χ * P Ψ χ := by
  rw [dy_P]
  linear_combination (-(P Ψ χ)) * two_mul_dy_δ Ψ χ

/-- (F4) The terms of `P` free of `y` are those of `1`. -/
theorem coeff₂_P_zero (Ψ χ : Formal) (m : ℕ) : coeff₂ (P Ψ χ) m 0 = if m = 0 then 1 else 0 :=
  coeff₂_exp_zero _ m

/-- (F4) `P Q = 1`: the two exponentials are inverse to each other. -/
theorem P_mul_Q (Ψ χ : Formal) : P Ψ χ * Q Ψ χ = 1 := by
  rw [mul_comm]
  exact exp_mul_exp_neg (coeff₂_δ_zero Ψ χ)

/-- `2 ∂_y Q = -e Q`. -/
theorem two_mul_dy_Q (Ψ χ : Formal) : 2 * dy (Q Ψ χ) = -(e Ψ χ * Q Ψ χ) := by
  rw [dy_Q]
  linear_combination (Q Ψ χ) * two_mul_dy_δ Ψ χ

/-- The terms of `Q` free of `y` are those of `1`. -/
theorem coeff₂_Q_zero (Ψ χ : Formal) (m : ℕ) : coeff₂ (Q Ψ χ) m 0 = if m = 0 then 1 else 0 :=
  coeff₂_exp_zero _ m

/-- (F4) for the coefficients: the recursion in `n` that determines `P` from `e`. -/
theorem coeff₂_P_succ (Ψ χ : Formal) (m n : ℕ) :
    2 * (((n : ℝ) + 1) * coeff₂ (P Ψ χ) m (n + 1)) = coeff₂ (e Ψ χ * P Ψ χ) m n := by
  rw [← two_mul_dy_P, two_eq_const, coeff₂_const_mul, coeff₂_dy]
  ring

/-- The recursion in `n` that determines `Q` from `e`. -/
theorem coeff₂_Q_succ (Ψ χ : Formal) (m n : ℕ) :
    2 * (((n : ℝ) + 1) * coeff₂ (Q Ψ χ) m (n + 1)) = -coeff₂ (e Ψ χ * Q Ψ χ) m n := by
  rw [← coeff₂_neg, ← two_mul_dy_Q, two_eq_const, coeff₂_const_mul, coeff₂_dy]
  ring

/-- The part of `P` without `y` is `1`. -/
theorem yzero_P (Ψ χ : Formal) : yzero (P Ψ χ) = 1 := yzero_exp _

/-- The part of `Q` without `y` is `1`. -/
theorem yzero_Q (Ψ χ : Formal) : yzero (Q Ψ χ) = 1 := yzero_exp _

/-- (F4) in integral form: `P = 1 + ½ ∫₀^y e P`. -/
theorem P_eq (Ψ χ : Formal) : P Ψ χ = 1 + const (1 / 2) * J1 (e Ψ χ * P Ψ χ) := by
  have h := two_mul_dy_P Ψ χ
  have hc := const_half_mul_two
  refine eq_of_dy_eq ?_ fun m => ?_
  · rw [dy_add, dy_one, zero_add, dy_const_mul, dy_J1]
    linear_combination const (1 / 2) * h - dy (P Ψ χ) * hc
  · rw [← coeff_yzero, ← coeff_yzero, map_add yzero, map_mul yzero, yzero_J1, mul_zero,
      add_zero, yzero_P, map_one yzero]

/-- The integral form for `Q`: `Q = 1 - ½ ∫₀^y e Q`. -/
theorem Q_eq (Ψ χ : Formal) : Q Ψ χ = 1 - const (1 / 2) * J1 (e Ψ χ * Q Ψ χ) := by
  have h := two_mul_dy_Q Ψ χ
  have hc := const_half_mul_two
  refine eq_of_dy_eq ?_ fun m => ?_
  · rw [dy_sub, dy_one, zero_sub, dy_const_mul, dy_J1]
    linear_combination const (1 / 2) * h - dy (Q Ψ χ) * hc
  · rw [← coeff_yzero, ← coeff_yzero, map_sub yzero, map_mul yzero, yzero_J1, mul_zero,
      sub_zero, yzero_Q, map_one yzero]

/-! ## The speed `a`: (Fa) -/

/-- The derivative of `(1 - y)²` in `y`. -/
theorem dy_one_sub_Y_sq : dy ((1 - Y) ^ 2) = -(2 * (1 - Y)) := by
  rw [dy_sq, dy_sub, dy_one, dy_Y]
  ring

/-- The integrand of the mass in terms of the energy density: `(1 - y)² kt = ½ e P`. -/
theorem kt_identity (Ψ χ : Formal) :
    (1 - Y) ^ 2 * kt Ψ χ = const (1 / 2) * (e Ψ χ * P Ψ χ) := by
  unfold kt e
  ring

/-- (Fa) `∂_y a = (1 - y)(1 + y) J2(kt)`. -/
theorem dy_a (Ψ χ : Formal) : dy (a Ψ χ) = (1 - Y) * (1 + Y) * J2 (kt Ψ χ) := by
  have hP := two_mul_dy_P Ψ χ
  have hJ := Y_mul_dy_J2 (kt Ψ χ)
  have hk := kt_identity Ψ χ
  have hc := const_half_mul_two
  have hd : dy (a Ψ χ) = dy (P Ψ χ) - (-(2 * (1 - Y)) * Y * J2 (kt Ψ χ) +
      (1 - Y) ^ 2 * (J2 (kt Ψ χ) + Y * dy (J2 (kt Ψ χ)))) := by
    unfold a
    rw [dy_sub, dy_mul, dy_mul, dy_one_sub_Y_sq, dy_Y]
    ring
  rw [hd]
  linear_combination (-(1 - Y) ^ 2) * hJ - hk + const (1 / 2) * hP - dy (P Ψ χ) * hc

/-- The part of `a` without `y` is `1`. -/
theorem yzero_a (Ψ χ : Formal) : yzero (a Ψ χ) = 1 := by
  unfold a
  rw [map_sub yzero, map_mul yzero, map_mul yzero, yzero_Y, mul_zero, zero_mul, sub_zero,
    yzero_P]

/-- The terms of `a` free of `y` are those of `1`: the speed is `1` at the centre. -/
theorem coeff₂_a_zero (Ψ χ : Formal) (m : ℕ) : coeff₂ (a Ψ χ) m 0 = if m = 0 then 1 else 0 := by
  rw [← coeff_yzero, yzero_a, PowerSeries.coeff_one]

/-- Multiplying by `a` does not change the terms free of `y`. -/
theorem coeff₂_a_mul_zero (Ψ χ V : Formal) (m : ℕ) :
    coeff₂ (a Ψ χ * V) m 0 = coeff₂ V m 0 := by
  rw [← coeff_yzero, map_mul yzero, yzero_a, one_mul, coeff_yzero]

/-- The derivative in `y` of the product `a g`, expanded with (Fa) and the formula for
`∂_y g`. -/
theorem dy_a_mul_g (Ψ χ : Formal) : dy (a Ψ χ * g Ψ) =
    (1 - Y) * (1 + Y) * J2 (kt Ψ χ) * g Ψ + a Ψ χ * ((1 - Y) * dy (dy Ψ) - 3 * dy Ψ) := by
  rw [dy_mul, dy_a, dy_g]

/-! ## The metric function `A`: (F5) and (F6) -/

/-- (F6) `1 - A = (1 - y)² Mm`, so that `A = 1` at the boundary `y = 1`. -/
theorem one_sub_A (Ψ χ : Formal) : 1 - A Ψ χ = (1 - Y) ^ 2 * Mm Ψ χ := by
  have h := P_mul_Q Ψ χ
  unfold A a Mm
  linear_combination (-1 : Formal) * h

/-- (F6) `a = A P`: the function `a` is the speed `A e^{-δ}`. -/
theorem a_eq_A_mul_P (Ψ χ : Formal) : a Ψ χ = A Ψ χ * P Ψ χ := by
  have h := P_mul_Q Ψ χ
  unfold A
  linear_combination (-(a Ψ χ)) * h

/-- The part of `A` without `y` is `1`. -/
theorem yzero_A (Ψ χ : Formal) : yzero (A Ψ χ) = 1 := by
  unfold A
  rw [map_mul yzero, yzero_a, yzero_Q, mul_one]

/-- (F6) The terms of `A` free of `y` are those of `1`: `A = 1` at the centre `y = 0`. -/
theorem coeff₂_A_zero (Ψ χ : Formal) (m : ℕ) : coeff₂ (A Ψ χ) m 0 = if m = 0 then 1 else 0 := by
  rw [← coeff_yzero, yzero_A, PowerSeries.coeff_one]

/-- (F5) The constraint for `A`, multiplied by `2`:
`2 y (1 - y) ∂_y A = 2 (1 + y)(1 - A) - y (1 - y) A e`. -/
theorem A_equation (Ψ χ : Formal) :
    2 * Y * (1 - Y) * dy (A Ψ χ) =
      2 * (1 + Y) * (1 - A Ψ χ) - Y * (1 - Y) * A Ψ χ * e Ψ χ := by
  have hδ := two_mul_dy_δ Ψ χ
  have ha := dy_a Ψ χ
  have hPQ := P_mul_Q Ψ χ
  have hQ := dy_Q Ψ χ
  have hdef : a Ψ χ = P Ψ χ - (1 - Y) ^ 2 * Y * J2 (kt Ψ χ) := rfl
  have hA : A Ψ χ = a Ψ χ * Q Ψ χ := rfl
  rw [hA, dy_mul, hQ]
  linear_combination (Y * (1 - Y) * a Ψ χ * Q Ψ χ) * hδ + (2 * Y * (1 - Y) * Q Ψ χ) * ha +
    (2 * (1 + Y) * Q Ψ χ) * hdef + (2 * (1 + Y)) * hPQ

/-- (F5) in the form of `AdSRegularSystem`:
`y (1 - y) ∂_y A = (1 + y)(1 - A) - y (1 - y) A e / 2`. -/
theorem A_equation_half (Ψ χ : Formal) :
    Y * (1 - Y) * dy (A Ψ χ) =
      (1 + Y) * (1 - A Ψ χ) - const (1 / 2) * (Y * (1 - Y) * A Ψ χ * e Ψ χ) := by
  have h := A_equation Ψ χ
  have hc := const_half_mul_two
  linear_combination const (1 / 2) * h -
    (Y * (1 - Y) * dy (A Ψ χ) - (1 + Y) * (1 - A Ψ χ)) * hc

end
end Theory.AdSSeries
