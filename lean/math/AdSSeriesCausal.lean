import math.AdSSeriesSystem

/-!
# Causality in `t` of the operations on formal series

Two formal series `U V` in `t` and `y` agree up to order `M` in `t`, written `EqT M U V`, if their
coefficients of `tᵐ` coincide for all `m ≤ M`. This file proves that every operation used in the
regular Einstein–scalar system respects this relation: sums, differences, products, powers, the
derivative `dy`, the integral operators `J1` and `J2`, the exponential `exp`, and therefore the
functions `g`, `quad`, `e`, `δ`, `P`, `Q`, `kt`, `a`, `Mm`, `A` of `AdSSeriesSystem`. A series
agrees up to order `M` with its truncation `truncT M U`.

The reasons are elementary. The operators `dy`, `J1`, `J2` act on each coefficient of `tᵐ`
separately. The coefficient of `tᵐ` of a product only involves coefficients of index at most `m`.
Each coefficient of `exp U` is a coefficient of a finite sum of powers of `U`.

This is what makes the recursion for the formal solution well defined: the coefficient of `tᴹ` of
the right-hand sides only depends on the coefficients of `Ψ` and `χ` up to `tᴹ`.

Algebra only: nothing is said about convergence, and no equation is solved in this file.
-/
namespace Theory.AdSSeries
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-- Two formal series agree in the coefficients of `tᵐ` for all `m ≤ M`. -/
def EqT (M : ℕ) (U V : Formal) : Prop :=
  ∀ m, m ≤ M → PowerSeries.coeff m U = PowerSeries.coeff m V

/-- Agreement up to order `M` is reflexive. -/
theorem eqT_refl (M : ℕ) (U : Formal) : EqT M U U := fun _ _ => rfl

/-- Agreement up to order `M` is symmetric. -/
theorem eqT_symm {M : ℕ} {U V : Formal} (h : EqT M U V) : EqT M V U :=
  fun m hm => (h m hm).symm

/-- Agreement up to order `M` is transitive. -/
theorem eqT_trans {M : ℕ} {U V W : Formal} (h : EqT M U V) (h' : EqT M V W) : EqT M U W :=
  fun m hm => (h m hm).trans (h' m hm)

/-- Agreement up to order `N` gives agreement up to every lower order. -/
theorem eqT_of_le {M N : ℕ} {U V : Formal} (h : EqT N U V) (hMN : M ≤ N) : EqT M U V :=
  fun m hm => h m (hm.trans hMN)

/-! ## Truncation in `t` -/

/-- The truncation at order `M` in `t`: the coefficients of `tᵐ` with `m > M` are set to zero. -/
def truncT (M : ℕ) (U : Formal) : Formal :=
  PowerSeries.mk fun m => if m ≤ M then PowerSeries.coeff m U else 0

/-- The coefficients of `tᵐ` of a truncation. -/
theorem coeff_truncT (M : ℕ) (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (truncT M U) = if m ≤ M then PowerSeries.coeff m U else 0 := by
  unfold truncT
  rw [PowerSeries.coeff_mk]

/-- The coefficients of a truncation. -/
theorem coeff₂_truncT (M : ℕ) (U : Formal) (m n : ℕ) :
    coeff₂ (truncT M U) m n = if m ≤ M then coeff₂ U m n else 0 := by
  unfold coeff₂
  rw [coeff_truncT]
  by_cases hm : m ≤ M
  · rw [ite_eq_left hm, ite_eq_left hm]
  · rw [ite_eq_right hm, ite_eq_right hm, map_zero]

/-- A series agrees with its truncation at order `M` up to `tᴹ`. -/
theorem eqT_truncT (M : ℕ) (U : Formal) : EqT M (truncT M U) U := fun m hm => by
  rw [coeff_truncT, ite_eq_left hm]

/-- Truncation in `t` commutes with the derivative in `y`. -/
theorem dy_truncT (M : ℕ) (U : Formal) : dy (truncT M U) = truncT M (dy U) := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_dy, coeff_truncT, coeff_truncT, coeff_dy]
  by_cases hm : m ≤ M
  · rw [ite_eq_left hm, ite_eq_left hm]
  · rw [ite_eq_right hm, ite_eq_right hm, map_zero]

/-! ## Ring operations -/

/-- Sums respect agreement up to order `M`. -/
theorem eqT_add {M : ℕ} {U U' V V' : Formal} (hU : EqT M U U') (hV : EqT M V V') :
    EqT M (U + V) (U' + V') := fun m hm => by
  rw [map_add, map_add, hU m hm, hV m hm]

/-- Negation respects agreement up to order `M`. -/
theorem eqT_neg {M : ℕ} {U U' : Formal} (hU : EqT M U U') : EqT M (-U) (-U') := fun m hm => by
  rw [map_neg, map_neg, hU m hm]

/-- Differences respect agreement up to order `M`. -/
theorem eqT_sub {M : ℕ} {U U' V V' : Formal} (hU : EqT M U U') (hV : EqT M V V') :
    EqT M (U - V) (U' - V') := fun m hm => by
  rw [map_sub, map_sub, hU m hm, hV m hm]

/-- The coefficient of `tᵐ` of a product only involves coefficients of index at most `m`. -/
theorem eqT_mul {M : ℕ} {U U' V V' : Formal} (hU : EqT M U U') (hV : EqT M V V') :
    EqT M (U * V) (U' * V') := fun m hm => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hU p.1 (by omega), hV p.2 (by omega)]

/-- Powers respect agreement up to order `M`. -/
theorem eqT_pow {M : ℕ} {U U' : Formal} (hU : EqT M U U') (k : ℕ) :
    EqT M (U ^ k) (U' ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact eqT_refl M 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact eqT_mul ih hU

/-! ## The operators in `y` -/

/-- The derivative in `y` respects agreement up to order `M`. -/
theorem eqT_dy {M : ℕ} {U U' : Formal} (h : EqT M U U') : EqT M (dy U) (dy U') :=
  fun m hm => by
    rw [coeff_dy, coeff_dy, h m hm]

/-- `J1` acts on each coefficient of `tᵐ` separately. -/
theorem coeff_J1 (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (J1 U) = PowerSeries.mk fun n =>
      if n = 0 then 0 else PowerSeries.coeff (n - 1) (PowerSeries.coeff m U) / (n : ℝ) := by
  unfold J1 coeff₂
  rw [PowerSeries.coeff_mk]

/-- `J1` respects agreement up to order `M`. -/
theorem eqT_J1 {M : ℕ} {U U' : Formal} (h : EqT M U U') : EqT M (J1 U) (J1 U') :=
  fun m hm => by
    rw [coeff_J1, coeff_J1, h m hm]

/-- `J2` acts on each coefficient of `tᵐ` separately. -/
theorem coeff_J2 (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (J2 U) = PowerSeries.mk fun n =>
      PowerSeries.coeff n (PowerSeries.coeff m U) / ((n : ℝ) + 2) := by
  unfold J2 coeff₂
  rw [PowerSeries.coeff_mk]

/-- `J2` respects agreement up to order `M`. -/
theorem eqT_J2 {M : ℕ} {U U' : Formal} (h : EqT M U U') : EqT M (J2 U) (J2 U') :=
  fun m hm => by
    rw [coeff_J2, coeff_J2, h m hm]

/-! ## The exponential -/

/-- Each coefficient of `exp U` is a coefficient of a partial sum of the exponential series. -/
theorem coeff_exp (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (exp U) = PowerSeries.mk fun n =>
      PowerSeries.coeff n (PowerSeries.coeff m (expSum U n)) := by
  unfold exp expSum coeff₂
  rw [PowerSeries.coeff_mk]

/-- The partial sums of the exponential series respect agreement up to order `M`. -/
theorem eqT_expSum {M : ℕ} {U U' : Formal} (h : EqT M U U') (K : ℕ) :
    EqT M (expSum U K) (expSum U' K) := by
  induction K with
  | zero =>
    rw [expSum_zero, expSum_zero]
    exact eqT_refl M 1
  | succ K ih =>
    rw [expSum_succ, expSum_succ]
    exact eqT_add ih (eqT_mul (eqT_refl M _) (eqT_pow h (K + 1)))

/-- The exponential respects agreement up to order `M`. -/
theorem eqT_exp {M : ℕ} {U U' : Formal} (h : EqT M U U') : EqT M (exp U) (exp U') :=
  fun m hm => by
    rw [coeff_exp, coeff_exp]
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eqT_expSum h n m hm]

/-! ## The functions of the regular system -/

section System

variable {M : ℕ} {Ψ Ψ' χ χ' : Formal}

/-- `g` at order `M` in `t` only depends on `Ψ` up to order `M`. -/
theorem eqT_g (h : EqT M Ψ Ψ') : EqT M (g Ψ) (g Ψ') := by
  unfold g
  exact eqT_sub (eqT_mul (eqT_refl M (1 - Y)) (eqT_dy h)) (eqT_mul (eqT_refl M 2) h)

/-- `quad` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_quad (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (quad Ψ χ) (quad Ψ' χ') := by
  unfold quad
  exact eqT_add (eqT_mul (eqT_refl M (4 * Y)) (eqT_pow (eqT_g h) 2))
    (eqT_mul (eqT_refl M (1 - Y)) (eqT_pow hχ 2))

/-- The energy density at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_e (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (e Ψ χ) (e Ψ' χ') := by
  unfold e
  exact eqT_mul (eqT_refl M ((1 - Y) ^ 3)) (eqT_quad h hχ)

/-- `δ` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_δ (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (δ Ψ χ) (δ Ψ' χ') := by
  unfold δ
  exact eqT_mul (eqT_refl M (const (-1 / 2))) (eqT_J1 (eqT_e h hχ))

/-- `P` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_P (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (P Ψ χ) (P Ψ' χ') := by
  unfold P
  exact eqT_exp (eqT_neg (eqT_δ h hχ))

/-- `Q` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_Q (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (Q Ψ χ) (Q Ψ' χ') := by
  unfold Q
  exact eqT_exp (eqT_δ h hχ)

/-- `kt` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_kt (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (kt Ψ χ) (kt Ψ' χ') := by
  unfold kt
  exact eqT_mul (eqT_mul (eqT_mul (eqT_refl M (const (1 / 2))) (eqT_P h hχ))
    (eqT_refl M (1 - Y))) (eqT_quad h hχ)

/-- The speed `a` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_a (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (a Ψ χ) (a Ψ' χ') := by
  unfold a
  exact eqT_sub (eqT_P h hχ) (eqT_mul (eqT_refl M ((1 - Y) ^ 2 * Y)) (eqT_J2 (eqT_kt h hχ)))

/-- The mass `Mm` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_Mm (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (Mm Ψ χ) (Mm Ψ' χ') := by
  unfold Mm
  exact eqT_mul (eqT_mul (eqT_refl M Y) (eqT_Q h hχ)) (eqT_J2 (eqT_kt h hχ))

/-- The metric function `A` at order `M` in `t` only depends on `Ψ` and `χ` up to order `M`. -/
theorem eqT_A (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') : EqT M (A Ψ χ) (A Ψ' χ') := by
  unfold A
  exact eqT_mul (eqT_a h hχ) (eqT_Q h hχ)

end System

end
end Theory.AdSSeries
