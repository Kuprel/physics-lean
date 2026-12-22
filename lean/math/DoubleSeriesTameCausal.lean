import math.DoubleSeriesTame

/-!
# Causality in the order of `t`

Two formal series `U`, `V` in `t` and `y` agree to order `M`, `AgreeTo M U V`, when they have the
same coefficients of `tᵐ` for all `m ≤ M`. The operations used in the regular Einstein–scalar
system are causal: the coefficient of `tᵐ` in the result only depends on the coefficients of
`tⁱ`, `i ≤ m`, of the arguments. Precisely, agreement to order `M` is preserved by sums,
differences, products, powers, constant multiples, the factor `y`, the integral operators `J1`
and `J2`, the derivative in `y`, and the exponential. The derivative in `t` loses one order
(`AgreeTo.dt`), and conversely two series with the same coefficient of `t⁰` whose derivatives in
`t` agree to order `M` agree to order `M + 1` (`AgreeTo.of_dt`). Two series that agree to every
order are equal (`eq_of_forall_agreeTo`).

A tame bound up to order `M` only involves the coefficients of `tᵐ`, `m ≤ M`, so it passes from
`U` to any `V` that agrees with `U` to order `M` (`Tame.congr_agree`, `DTame.congr_agree`).
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

/-- Two series agree to order `M` in `t`: they have the same coefficients of `tᵐ` for
`m ≤ M`. -/
def AgreeTo (M : ℕ) (U V : Formal) : Prop :=
  ∀ m ≤ M, PowerSeries.coeff m U = PowerSeries.coeff m V

/-- Agreement to order `M` in terms of the coefficients of `tᵐ yⁿ`. -/
theorem agreeTo_iff_coeff₂ {M : ℕ} {U V : Formal} :
    AgreeTo M U V ↔ ∀ m ≤ M, ∀ n, coeff₂ U m n = coeff₂ V m n :=
  ⟨fun h m hm _ => by
      unfold coeff₂
      rw [h m hm],
    fun h m hm => PowerSeries.ext fun n => h m hm n⟩

/-- Agreement to order `0` is equality of the coefficients of `t⁰`. -/
theorem agreeTo_zero_iff {U V : Formal} :
    AgreeTo 0 U V ↔ PowerSeries.coeff 0 U = PowerSeries.coeff 0 V :=
  ⟨fun h => h 0 le_rfl, fun h m hm => by
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact h⟩

/-- Two series that agree to every order are equal. -/
theorem eq_of_forall_agreeTo {U V : Formal} (h : ∀ M, AgreeTo M U V) : U = V :=
  PowerSeries.ext fun m => h m m le_rfl

namespace AgreeTo
variable {M : ℕ} {U V U' V' : Formal}

theorem refl (M : ℕ) (U : Formal) : AgreeTo M U U := fun _ _ => rfl

theorem symm (h : AgreeTo M U V) : AgreeTo M V U := fun m hm => (h m hm).symm

theorem trans {W : Formal} (h₁ : AgreeTo M U V) (h₂ : AgreeTo M V W) : AgreeTo M U W :=
  fun m hm => (h₁ m hm).trans (h₂ m hm)

/-- Agreement to order `M` implies agreement to any lower order. -/
theorem mono {M' : ℕ} (h : AgreeTo M U V) (hM : M' ≤ M) : AgreeTo M' U V :=
  fun m hm => h m (hm.trans hM)

/-- From order `M` to order `M + 1`: it is enough to add the coefficient of `tᴹ⁺¹`. -/
theorem succ (h : AgreeTo M U V)
    (hM : PowerSeries.coeff (M + 1) U = PowerSeries.coeff (M + 1) V) : AgreeTo (M + 1) U V :=
  fun m hm => by
    rcases hm.lt_or_eq with hlt | rfl
    · exact h m (Nat.lt_succ_iff.mp hlt)
    · exact hM

theorem add (h₁ : AgreeTo M U U') (h₂ : AgreeTo M V V') : AgreeTo M (U + V) (U' + V') :=
  fun m hm => by rw [map_add, map_add, h₁ m hm, h₂ m hm]

theorem neg (h : AgreeTo M U U') : AgreeTo M (-U) (-U') :=
  fun m hm => by rw [map_neg, map_neg, h m hm]

theorem sub (h₁ : AgreeTo M U U') (h₂ : AgreeTo M V V') : AgreeTo M (U - V) (U' - V') :=
  fun m hm => by rw [map_sub, map_sub, h₁ m hm, h₂ m hm]

/-- The coefficient of `tᵐ` in a product only involves the coefficients of `tⁱ`, `i ≤ m`, of the
factors. -/
theorem mul (h₁ : AgreeTo M U U') (h₂ : AgreeTo M V V') : AgreeTo M (U * V) (U' * V') := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

/-- Powers are causal, as products are. -/
theorem pow (h : AgreeTo M U U') (k : ℕ) : AgreeTo M (U ^ k) (U' ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact AgreeTo.refl M 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem const_mul (h : AgreeTo M U U') (c : ℝ) : AgreeTo M (const c * U) (const c * U') :=
  (AgreeTo.refl M (const c)).mul h

theorem Y_mul (h : AgreeTo M U U') : AgreeTo M (Y * U) (Y * U') :=
  (AgreeTo.refl M Y).mul h

end AgreeTo

section
variable {M : ℕ} {U V : Formal}

/-- The coefficient of `tᵐ` in `J1 U` only involves the coefficient of `tᵐ` in `U`. -/
theorem AgreeTo.J1 (h : AgreeTo M U V) : AgreeTo M (J1 U) (J1 V) :=
  agreeTo_iff_coeff₂.mpr fun m hm _ => by
    rw [coeff₂_J1, coeff₂_J1, agreeTo_iff_coeff₂.mp h m hm]

/-- The coefficient of `tᵐ` in `J2 U` only involves the coefficient of `tᵐ` in `U`. -/
theorem AgreeTo.J2 (h : AgreeTo M U V) : AgreeTo M (J2 U) (J2 V) :=
  agreeTo_iff_coeff₂.mpr fun m hm _ => by
    rw [coeff₂_J2, coeff₂_J2, agreeTo_iff_coeff₂.mp h m hm]

/-- The coefficient of `tᵐ` in `∂_yU` only involves the coefficient of `tᵐ` in `U`. -/
theorem AgreeTo.dy (h : AgreeTo M U V) : AgreeTo M (dy U) (dy V) :=
  agreeTo_iff_coeff₂.mpr fun m hm _ => by
    rw [coeff₂_dy, coeff₂_dy, agreeTo_iff_coeff₂.mp h m hm]

/-- The coefficient of `tᵐ` in `exp U` only involves the coefficients of `tⁱ`, `i ≤ m`, of
`U`. -/
theorem AgreeTo.exp (h : AgreeTo M U V) : AgreeTo M (exp U) (exp V) :=
  agreeTo_iff_coeff₂.mpr fun m hm n => by
    rw [coeff₂_exp, coeff₂_exp]
    exact Finset.sum_congr rfl fun k _ => by rw [agreeTo_iff_coeff₂.mp (h.pow k) m hm n]

/-- The derivative in `t` loses one order: the coefficient of `tᵐ` in `∂ₜU` is the coefficient
of `tᵐ⁺¹` in `U`, times `m + 1`. -/
theorem AgreeTo.dt (h : AgreeTo (M + 1) U V) : AgreeTo M (dt U) (dt V) :=
  fun m hm => by rw [coeff_dt, coeff_dt, h (m + 1) (Nat.add_le_add_right hm 1)]

/-- Conversely, two series with the same coefficient of `t⁰` whose derivatives in `t` agree to
order `M` agree to order `M + 1`. -/
theorem AgreeTo.of_dt (h0 : PowerSeries.coeff 0 U = PowerSeries.coeff 0 V)
    (h : AgreeTo M (DoubleSeries.dt U) (DoubleSeries.dt V)) : AgreeTo (M + 1) U V := by
  intro m hm
  cases m with
  | zero => exact h0
  | succ m =>
    refine PowerSeries.ext fun n => ?_
    have h1 := agreeTo_iff_coeff₂.mp h m (by omega) n
    rw [coeff₂_dt, coeff₂_dt] at h1
    have hm' : ((m : ℝ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hm' h1

end

/-- A tame bound up to order `M` passes to any series that agrees to order `M`. -/
theorem Tame.congr_agree {K ρ₀ B : ℝ} {M : ℕ} {U V : Formal} (h : Tame K ρ₀ B M U)
    (hUV : AgreeTo M U V) : Tame K ρ₀ B M V :=
  h.congr_coeff fun m hm => (hUV m hm).symm

/-- The same for series that are tame after the loss of one derivative. -/
theorem DTame.congr_agree {K ρ₀ B : ℝ} {M : ℕ} {U V : Formal} (h : DTame K ρ₀ B M U)
    (hUV : AgreeTo M U V) : DTame K ρ₀ B M V :=
  h.congr_coeff fun m hm => (hUV m hm).symm

end
end Theory.DoubleSeries
