import math.AdSSeriesSolution

/-!
# Checks for the formal power series solution of the regular Einstein–scalar system

The examples restate the main identities of `AdSSeriesSystem` and `AdSSeriesSolution` with the
definitions written out, so that the formulas can be compared with `AdSRegularSystem`: the
constraint equations (F3)–(F6) for arbitrary formal series, and the evolution equations (F1),
(F2) with the data (F7) for the series `psi c`, `chi c`. They also record the first coefficients
of the solution. The axiom reports cover the main results. Everything is algebra of formal
power series: no convergence is claimed.
-/

open Theory.DoubleSeries Theory.AdSSeries

/-- The definitions, written out. -/
example (Ψ χ : Formal) :
    g Ψ = (1 - Y) * dy Ψ - 2 * Ψ ∧
    quad Ψ χ = 4 * Y * (g Ψ) ^ 2 + (1 - Y) * χ ^ 2 ∧
    e Ψ χ = (1 - Y) ^ 3 * quad Ψ χ ∧
    δ Ψ χ = const (-1 / 2) * J1 (e Ψ χ) ∧
    P Ψ χ = exp (-(δ Ψ χ)) ∧
    Q Ψ χ = exp (δ Ψ χ) ∧
    kt Ψ χ = const (1 / 2) * P Ψ χ * (1 - Y) * quad Ψ χ ∧
    a Ψ χ = P Ψ χ - (1 - Y) ^ 2 * Y * J2 (kt Ψ χ) ∧
    Mm Ψ χ = Y * Q Ψ χ * J2 (kt Ψ χ) ∧
    A Ψ χ = a Ψ χ * Q Ψ χ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The calculus of the derivative in `y` and of the two integral operators. -/
example (U V : Formal) (c : ℝ) :
    dy (U + V) = dy U + dy V ∧ dy (U * V) = dy U * V + U * dy V ∧ dy (const c) = 0 ∧
    dy Y = 1 ∧ dy (J1 U) = U ∧ Y * dy (J2 U) = U - 2 * J2 U ∧ dy (Y ^ 2 * J2 U) = Y * U ∧
    dy (dt U) = dt (dy U) :=
  ⟨dy_add U V, dy_mul U V, dy_const c, dy_Y, dy_J1 U, Y_mul_dy_J2 U, dy_Y_sq_mul_J2 U, dy_dt U⟩

/-- The exponential of a series without terms free of `y`. -/
example (U : Formal) (hU : ∀ m, coeff₂ U m 0 = 0) :
    dy (exp U) = dy U * exp U ∧ exp U * exp (-U) = 1 ∧
    ∀ m, coeff₂ (exp U) m 0 = if m = 0 then 1 else 0 :=
  ⟨dy_exp hU, exp_mul_exp_neg hU, coeff₂_exp_zero U⟩

/-- (F3) The constraint for `δ`, and `δ = 0` at the centre. -/
example (Ψ χ : Formal) : 2 * dy (δ Ψ χ) = -(e Ψ χ) ∧ ∀ m, coeff₂ (δ Ψ χ) m 0 = 0 :=
  ⟨two_mul_dy_δ Ψ χ, coeff₂_δ_zero Ψ χ⟩

/-- (F4) The exponential `P = e^{-δ}` and its inverse `Q`. -/
example (Ψ χ : Formal) :
    2 * dy (P Ψ χ) = e Ψ χ * P Ψ χ ∧ (∀ m, coeff₂ (P Ψ χ) m 0 = if m = 0 then 1 else 0) ∧
    P Ψ χ * Q Ψ χ = 1 :=
  ⟨two_mul_dy_P Ψ χ, coeff₂_P_zero Ψ χ, P_mul_Q Ψ χ⟩

/-- (Fa) The derivative of the speed. -/
example (Ψ χ : Formal) : dy (a Ψ χ) = (1 - Y) * (1 + Y) * J2 (kt Ψ χ) :=
  dy_a Ψ χ

/-- (F5) The constraint for `A`. -/
example (Ψ χ : Formal) :
    2 * Y * (1 - Y) * dy (A Ψ χ) =
      2 * (1 + Y) * (1 - A Ψ χ) - Y * (1 - Y) * A Ψ χ * e Ψ χ :=
  A_equation Ψ χ

/-- (F6) `A = 1` at the centre, `1 - A` vanishes to second order at the boundary, `a = A P`. -/
example (Ψ χ : Formal) :
    (∀ m, coeff₂ (A Ψ χ) m 0 = if m = 0 then 1 else 0) ∧
    1 - A Ψ χ = (1 - Y) ^ 2 * Mm Ψ χ ∧ a Ψ χ = A Ψ χ * P Ψ χ :=
  ⟨coeff₂_A_zero Ψ χ, one_sub_A Ψ χ, a_eq_A_mul_P Ψ χ⟩

/-- The derivative of `g`. -/
example (Ψ : Formal) : dy (g Ψ) = (1 - Y) * dy (dy Ψ) - 3 * dy Ψ :=
  dy_g Ψ

/-- (F7) The data at `t = 0`. -/
example (c : ℝ) (n : ℕ) :
    coeff₂ (psi c) 0 n = (if n = 0 then c else 0) ∧ coeff₂ (chi c) 0 n = 0 :=
  ⟨coeff₂_psi_zero c n, coeff₂_chi_zero c n⟩

/-- (F1) and (F2) The evolution equations. -/
example (c : ℝ) :
    dt (psi c) = a (psi c) (chi c) * chi c ∧
    dt (chi c) =
      8 * (a (psi c) (chi c) * g (psi c)) + 4 * Y * dy (a (psi c) (chi c) * g (psi c)) :=
  ⟨psi_equation c, chi_equation c⟩

/-- (F1) and (F2) for the coefficients of `tᵐ`, with a scalar multiplication. -/
example (c : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) • PowerSeries.coeff (m + 1) (psi c) =
        PowerSeries.coeff m (a (psi c) (chi c) * chi c) ∧
    ((m : ℝ) + 1) • PowerSeries.coeff (m + 1) (chi c) =
        PowerSeries.coeff m (8 * (a (psi c) (chi c) * g (psi c)) +
          4 * Y * dy (a (psi c) (chi c) * g (psi c))) :=
  ⟨psi_coeff_succ c m, chi_coeff_succ c m⟩

/-- (F1) and (F2) for the coefficients of `tᵐ yⁿ`. -/
example (c : ℝ) (m n : ℕ) :
    ((m : ℝ) + 1) * coeff₂ (psi c) (m + 1) n = coeff₂ (a (psi c) (chi c) * chi c) m n ∧
    ((m : ℝ) + 1) * coeff₂ (chi c) (m + 1) n =
      coeff₂ (8 * (a (psi c) (chi c) * g (psi c)) +
        4 * Y * dy (a (psi c) (chi c) * g (psi c))) m n :=
  ⟨psi_coeff₂_succ c m n, chi_coeff₂_succ c m n⟩

/-- First order forms: the evolution of `g` and of `∂_y Ψ`. -/
example (c : ℝ) :
    dt (g (psi c)) =
      (1 - Y) * dy (a (psi c) (chi c) * chi c) - 2 * (a (psi c) (chi c) * chi c) ∧
    dt (dy (psi c)) = dy (a (psi c) (chi c) * chi c) :=
  ⟨g_equation c, dy_psi_equation c⟩

/-- (F4) in integral form, for `P` and for `Q`. -/
example (Ψ χ : Formal) :
    P Ψ χ = 1 + const (1 / 2) * J1 (e Ψ χ * P Ψ χ) ∧
    Q Ψ χ = 1 - const (1 / 2) * J1 (e Ψ χ * Q Ψ χ) :=
  ⟨P_eq Ψ χ, Q_eq Ψ χ⟩

/-- The trivial solution. -/
example : psi 0 = 0 ∧ chi 0 = 0 := ⟨psi_zero, chi_zero⟩

/-- The trivial solution, written with the constant series and with coefficients. -/
example : psi 0 = const 0 ∧ chi 0 = const 0 ∧
    ∀ m n, coeff₂ (psi 0) m n = 0 ∧ coeff₂ (chi 0) m n = 0 := by
  rw [psi_zero, chi_zero, const_zero]
  exact ⟨rfl, rfl, fun m n => ⟨coeff₂_zero m n, coeff₂_zero m n⟩⟩

/-- Uniqueness: formal series with the data (F7) that solve (F1) and (F2) are `psi c`, `chi c`. -/
example (c : ℝ) (Ψ χ : Formal)
    (hΨ : ∀ n, coeff₂ Ψ 0 n = if n = 0 then c else 0) (hχ : ∀ n, coeff₂ χ 0 n = 0)
    (h1 : dt Ψ = a Ψ χ * χ)
    (h2 : dt χ = 8 * (a Ψ χ * g Ψ) + 4 * Y * dy (a Ψ χ * g Ψ)) :
    Ψ = psi c ∧ χ = chi c :=
  solution_unique c hΨ hχ h1 h2

/-- The constraints in the form of `AdSRegularSystem`, without the factor `2`. -/
example (Ψ χ : Formal) :
    dy (δ Ψ χ) = const (-1 / 2) * e Ψ χ ∧
    Y * (1 - Y) * dy (A Ψ χ) =
      (1 + Y) * (1 - A Ψ χ) - const (1 / 2) * (Y * (1 - Y) * A Ψ χ * e Ψ χ) :=
  ⟨dy_δ Ψ χ, A_equation_half Ψ χ⟩

/-- The first coefficients at the centre: the lowest mode starts like `c cos 4t`. -/
example (c : ℝ) :
    coeff₂ (psi c) 0 0 = c ∧ PowerSeries.coeff 1 (psi c) = 0 ∧ coeff₂ (chi c) 1 0 = -16 * c ∧
    coeff₂ (psi c) 2 0 = -8 * c :=
  ⟨by rw [coeff₂_psi_zero, ite_eq_left rfl], coeff_psi_one c, coeff₂_chi_one_zero c,
    coeff₂_psi_two_zero c⟩

/-- With `c = 1`: the coefficient of `t²` of `Ψ` at the centre is `-8`. -/
example : coeff₂ (psi 1) 2 0 = -8 := by
  rw [coeff₂_psi_two_zero, mul_one]

/-- The recursion in truncated form: the next coefficients are computed from the truncations. -/
example (c : ℝ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (psi c) = PowerSeries.C (((m : ℝ) + 1)⁻¹) *
      PowerSeries.coeff m (a (truncT m (psi c)) (truncT m (chi c)) * truncT m (chi c)) :=
  coeff_psi_succ_truncT c m

/-- Causality: the coefficient of `tᴹ` of the speed only depends on the series up to `tᴹ`. -/
example {M : ℕ} {Ψ Ψ' χ χ' : Formal} (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') :
    PowerSeries.coeff M (a Ψ χ) = PowerSeries.coeff M (a Ψ' χ') :=
  eqT_a h hχ M le_rfl

#print axioms dy_mul
#print axioms dy_J1
#print axioms Y_mul_dy_J2
#print axioms dy_Y_sq_mul_J2
#print axioms eq_of_dy_eq
#print axioms two_mul_dy_δ
#print axioms coeff₂_δ_zero
#print axioms two_mul_dy_P
#print axioms coeff₂_P_zero
#print axioms P_mul_Q
#print axioms dy_a
#print axioms A_equation
#print axioms coeff₂_A_zero
#print axioms one_sub_A
#print axioms a_eq_A_mul_P
#print axioms dy_g
#print axioms dy_dt
#print axioms dy_exp
#print axioms exp_mul_exp_neg
#print axioms coeff₂_psi_zero
#print axioms coeff₂_chi_zero
#print axioms psi_equation
#print axioms chi_equation
#print axioms psi_coeff_succ
#print axioms chi_coeff_succ
#print axioms psi_coeff₂_succ
#print axioms chi_coeff₂_succ
#print axioms psi_zero
#print axioms chi_zero
#print axioms coeff_psi_one
#print axioms coeff₂_chi_one_zero
#print axioms coeff₂_psi_two_zero
#print axioms eqT_a
#print axioms solution_unique
#print axioms dy_δ
#print axioms A_equation_half
#print axioms two_mul_dy_Q
#print axioms dy_a_mul_g
#print axioms dt_g
#print axioms P_eq
#print axioms Q_eq
#print axioms coeff₂_exp_eq_sum
#print axioms g_equation
#print axioms dy_psi_equation
#print axioms chi_equation_expanded
#print axioms coeff_psi_succ_truncT
#print axioms coeff_chi_succ_truncT
