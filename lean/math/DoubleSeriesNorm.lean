import math.DoubleSeriesOps

/-!
# Weighted norms of formal double series

For a formal series `U = ∑ uₘₙ tᵐ yⁿ` and a radius `ρ ≥ 0` put

  `nrm ρ m U = ∑ₙ |uₘₙ| ρⁿ`,

the weighted `ℓ¹` norm of the coefficient of `tᵐ`. It is a sum of nonnegative terms and is taken
in `[0, ∞]`, so no convergence is assumed anywhere. This file proves the algebraic estimates:

* `nrm_add_le`, `nrm_neg`, `nrm_sub_le`, `nrm_sum_le`: the triangle inequality;
* `nrm_const`, `nrm_const_mul`: constants;
* `nrm_Y_mul`: multiplying by `y` multiplies the norm by `ρ`;
* `nrm_mul_le`: `nrm ρ m (U * V) ≤ ∑_{i+j=m} nrm ρ i U * nrm ρ j V`;
* `nrm_mono`: the norm increases with the radius.

The product estimate rests on the Cauchy product formula in `[0, ∞]`
(`tsum_mul_tsum_antidiagonal`) and on the norm `pnorm` of a power series in one variable, which
is submultiplicative. The lemmas with a hypothesis `0 ≤ ρ` are stated for nonnegative radii only.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

open Finset.HasAntidiagonal (antidiagonal)

/-! ## Coefficients -/

/-- The coefficients of a series given by a table of coefficients. -/
theorem coeff₂_mk (f : ℕ → ℕ → ℝ) (m n : ℕ) :
    coeff₂ (PowerSeries.mk fun i => PowerSeries.mk fun j => f i j) m n = f m n := by
  rw [coeff₂, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

theorem coeff₂_zero (m n : ℕ) : coeff₂ 0 m n = 0 := by
  unfold coeff₂
  rw [map_zero, map_zero]

theorem coeff₂_add (U V : Formal) (m n : ℕ) :
    coeff₂ (U + V) m n = coeff₂ U m n + coeff₂ V m n := by
  unfold coeff₂
  rw [map_add, map_add]

theorem coeff₂_neg (U : Formal) (m n : ℕ) : coeff₂ (-U) m n = -coeff₂ U m n := by
  unfold coeff₂
  rw [map_neg, map_neg]

theorem coeff₂_sub (U V : Formal) (m n : ℕ) :
    coeff₂ (U - V) m n = coeff₂ U m n - coeff₂ V m n := by
  unfold coeff₂
  rw [map_sub, map_sub]

theorem coeff₂_sum {ι : Type*} (s : Finset ι) (F : ι → Formal) (m n : ℕ) :
    coeff₂ (∑ i ∈ s, F i) m n = ∑ i ∈ s, coeff₂ (F i) m n := by
  unfold coeff₂
  rw [map_sum, map_sum]

/-- The coefficient of `tᵐ` in a constant. -/
theorem coeff_const (c : ℝ) (m : ℕ) :
    PowerSeries.coeff m (const c) = if m = 0 then PowerSeries.C c else 0 :=
  PowerSeries.coeff_C m (PowerSeries.C c)

/-- The coefficient of `tᵐ` in a constant multiple. -/
theorem coeff_const_mul (c : ℝ) (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (const c * U) = PowerSeries.C c * PowerSeries.coeff m U :=
  PowerSeries.coeff_C_mul m U (PowerSeries.C c)

theorem coeff₂_const_mul (c : ℝ) (U : Formal) (m n : ℕ) :
    coeff₂ (const c * U) m n = c * coeff₂ U m n := by
  unfold coeff₂
  rw [coeff_const_mul, PowerSeries.coeff_C_mul]

/-- The coefficient of `tᵐ` in `y U`. -/
theorem coeff_Y_mul (U : Formal) (m : ℕ) :
    PowerSeries.coeff m (Y * U) = PowerSeries.X * PowerSeries.coeff m U :=
  PowerSeries.coeff_C_mul m U PowerSeries.X

/-! ## The Cauchy product in `[0, ∞]` -/

/-- The Cauchy product formula for series with terms in `[0, ∞]`. No summability is needed. -/
theorem tsum_mul_tsum_antidiagonal (a b : ℕ → ENNReal) :
    (∑' i, a i) * (∑' j, b j) = ∑' n : ℕ, ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
  calc (∑' i, a i) * (∑' j, b j)
      = ∑' i, a i * ∑' j, b j := ENNReal.tsum_mul_right.symm
    _ = ∑' i, ∑' j, a i * b j := tsum_congr fun i => ENNReal.tsum_mul_left.symm
    _ = ∑' p : ℕ × ℕ, a p.1 * b p.2 := (ENNReal.tsum_prod (f := fun i j => a i * b j)).symm
    _ = ∑' x : (Σ n : ℕ, antidiagonal n), a (x.2 : ℕ × ℕ).1 * b (x.2 : ℕ × ℕ).2 :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : ℕ × ℕ => a p.1 * b p.2)).symm
    _ = ∑' n : ℕ, ∑' p : antidiagonal n, a (p : ℕ × ℕ).1 * b (p : ℕ × ℕ).2 :=
        ENNReal.tsum_sigma
          (fun (n : ℕ) (p : antidiagonal n) => a (p : ℕ × ℕ).1 * b (p : ℕ × ℕ).2)
    _ = ∑' n : ℕ, ∑ p ∈ antidiagonal n, a p.1 * b p.2 :=
        tsum_congr fun n =>
          Finset.tsum_subtype (antidiagonal n) (fun p : ℕ × ℕ => a p.1 * b p.2)

/-! ## The weighted norm of a power series in one variable -/

/-- The weighted `ℓ¹` norm `∑ₙ |fₙ| ρⁿ` of a power series in one variable, in `[0, ∞]`. -/
def pnorm (ρ : ℝ) (f : PowerSeries ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (|PowerSeries.coeff n f| * ρ ^ n)

theorem pnorm_zero (ρ : ℝ) : pnorm ρ 0 = 0 := by
  unfold pnorm
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  rw [map_zero, abs_zero, zero_mul, ENNReal.ofReal_zero]

theorem pnorm_add_le {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : PowerSeries ℝ) :
    pnorm ρ (f + g) ≤ pnorm ρ f + pnorm ρ g := by
  unfold pnorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h1 : 0 ≤ |PowerSeries.coeff n f| * ρ ^ n := mul_nonneg (abs_nonneg _) (pow_nonneg hρ n)
  have h2 : 0 ≤ |PowerSeries.coeff n g| * ρ ^ n := mul_nonneg (abs_nonneg _) (pow_nonneg hρ n)
  rw [← ENNReal.ofReal_add h1 h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hρ n)

theorem pnorm_neg (ρ : ℝ) (f : PowerSeries ℝ) : pnorm ρ (-f) = pnorm ρ f := by
  unfold pnorm
  simp only [map_neg, abs_neg]

theorem pnorm_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : PowerSeries ℝ) :
    pnorm ρ (f - g) ≤ pnorm ρ f + pnorm ρ g := by
  have h := pnorm_add_le hρ f (-g)
  rwa [pnorm_neg, ← sub_eq_add_neg] at h

theorem pnorm_sum_le {ρ : ℝ} (hρ : 0 ≤ ρ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) :
    pnorm ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pnorm ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pnorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pnorm_add_le hρ _ _).trans (add_le_add le_rfl ih)

/-- The norm of a constant. -/
theorem pnorm_C (ρ c : ℝ) : pnorm ρ (PowerSeries.C c) = ENNReal.ofReal |c| := by
  unfold pnorm
  rw [tsum_eq_single (0 : ℕ)]
  · rw [PowerSeries.coeff_zero_C, pow_zero, mul_one]
  · intro n hn
    rw [PowerSeries.coeff_C, ite_eq_right hn, abs_zero, zero_mul, ENNReal.ofReal_zero]

/-- A constant factor comes out of the norm. -/
theorem pnorm_C_mul (ρ c : ℝ) (f : PowerSeries ℝ) :
    pnorm ρ (PowerSeries.C c * f) = ENNReal.ofReal |c| * pnorm ρ f := by
  unfold pnorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_C_mul, abs_mul, mul_assoc, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Multiplying by the variable multiplies the norm by the radius. -/
theorem pnorm_X_mul {ρ : ℝ} (hρ : 0 ≤ ρ) (f : PowerSeries ℝ) :
    pnorm ρ (PowerSeries.X * f) = ENNReal.ofReal ρ * pnorm ρ f := by
  have h0 : ENNReal.ofReal (|PowerSeries.coeff 0 (PowerSeries.X * f)| * ρ ^ 0) = 0 := by
    rw [PowerSeries.coeff_zero_X_mul, abs_zero, zero_mul, ENNReal.ofReal_zero]
  have h1 : ∀ n : ℕ,
      ENNReal.ofReal (|PowerSeries.coeff (n + 1) (PowerSeries.X * f)| * ρ ^ (n + 1)) =
        ENNReal.ofReal ρ * ENNReal.ofReal (|PowerSeries.coeff n f| * ρ ^ n) := by
    intro n
    have e : |PowerSeries.coeff n f| * ρ ^ (n + 1) = ρ * (|PowerSeries.coeff n f| * ρ ^ n) := by
      ring
    rw [PowerSeries.coeff_succ_X_mul, e, ENNReal.ofReal_mul hρ]
  calc pnorm ρ (PowerSeries.X * f)
      = ENNReal.ofReal (|PowerSeries.coeff 0 (PowerSeries.X * f)| * ρ ^ 0) +
          ∑' n : ℕ,
            ENNReal.ofReal (|PowerSeries.coeff (n + 1) (PowerSeries.X * f)| * ρ ^ (n + 1)) :=
        tsum_eq_zero_add' ENNReal.summable
    _ = ∑' n : ℕ, ENNReal.ofReal ρ * ENNReal.ofReal (|PowerSeries.coeff n f| * ρ ^ n) := by
        rw [h0, zero_add]
        exact tsum_congr h1
    _ = ENNReal.ofReal ρ * pnorm ρ f := ENNReal.tsum_mul_left

/-- The norm is submultiplicative. -/
theorem pnorm_mul_le {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : PowerSeries ℝ) :
    pnorm ρ (f * g) ≤ pnorm ρ f * pnorm ρ g := by
  unfold pnorm
  rw [tsum_mul_tsum_antidiagonal]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h1 : |PowerSeries.coeff n (f * g)| * ρ ^ n ≤
      ∑ p ∈ antidiagonal n, |PowerSeries.coeff p.1 f| * ρ ^ p.1 *
        (|PowerSeries.coeff p.2 g| * ρ ^ p.2) := by
    calc |PowerSeries.coeff n (f * g)| * ρ ^ n
        = |∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g| * ρ ^ n := by
          rw [PowerSeries.coeff_mul]
      _ ≤ (∑ p ∈ antidiagonal n, |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hρ n)
      _ = ∑ p ∈ antidiagonal n, |PowerSeries.coeff p.1 f| * ρ ^ p.1 *
            (|PowerSeries.coeff p.2 g| * ρ ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hn : ρ ^ n = ρ ^ p.1 * ρ ^ p.2 := by
            rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
          rw [abs_mul, hn]
          ring
  calc ENNReal.ofReal (|PowerSeries.coeff n (f * g)| * ρ ^ n)
      ≤ ENNReal.ofReal (∑ p ∈ antidiagonal n, |PowerSeries.coeff p.1 f| * ρ ^ p.1 *
          (|PowerSeries.coeff p.2 g| * ρ ^ p.2)) := ENNReal.ofReal_le_ofReal h1
    _ = ∑ p ∈ antidiagonal n, ENNReal.ofReal (|PowerSeries.coeff p.1 f| * ρ ^ p.1 *
          (|PowerSeries.coeff p.2 g| * ρ ^ p.2)) :=
        ENNReal.ofReal_sum_of_nonneg fun p _ =>
          mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hρ _))
            (mul_nonneg (abs_nonneg _) (pow_nonneg hρ _))
    _ = ∑ p ∈ antidiagonal n, ENNReal.ofReal (|PowerSeries.coeff p.1 f| * ρ ^ p.1) *
          ENNReal.ofReal (|PowerSeries.coeff p.2 g| * ρ ^ p.2) :=
        Finset.sum_congr rfl fun p _ =>
          ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (pow_nonneg hρ _))

/-! ## The weighted norm of the coefficient of `tᵐ` -/

/-- The weighted norm `∑ₙ |uₘₙ| ρⁿ` of the coefficient of `tᵐ` in `U`, with values in `[0, ∞]`.
Each term is the nonnegative real number `|uₘₙ| ρⁿ`, for `ρ ≥ 0`. -/
def nrm (ρ : ℝ) (m : ℕ) (U : Formal) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (|coeff₂ U m n| * ρ ^ n)

/-- The norm of `U` at order `m` is the one-variable norm of the coefficient of `tᵐ`. -/
theorem nrm_eq_pnorm (ρ : ℝ) (m : ℕ) (U : Formal) :
    nrm ρ m U = pnorm ρ (PowerSeries.coeff m U) := rfl

/-- Each term of the sum is at most the norm. -/
theorem ofReal_coeff_le_nrm (ρ : ℝ) (m n : ℕ) (U : Formal) :
    ENNReal.ofReal (|coeff₂ U m n| * ρ ^ n) ≤ nrm ρ m U :=
  ENNReal.le_tsum (f := fun k => ENNReal.ofReal (|coeff₂ U m k| * ρ ^ k)) n

/-- The norm depends only on the coefficient of `tᵐ`. -/
theorem nrm_congr {U V : Formal} {m : ℕ} (h : PowerSeries.coeff m U = PowerSeries.coeff m V)
    (ρ : ℝ) : nrm ρ m U = nrm ρ m V := by
  rw [nrm_eq_pnorm, nrm_eq_pnorm, h]

/-- The norm increases with the radius. -/
theorem nrm_mono {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') (m : ℕ) (U : Formal) :
    nrm ρ m U ≤ nrm ρ' m U :=
  ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ h n) (abs_nonneg _))

/-- Comparison of two norms coefficient by coefficient. -/
theorem nrm_le_mul_of_forall {ρ c : ℝ} (hc : 0 ≤ c) {m m' : ℕ} {U V : Formal}
    (h : ∀ n, |coeff₂ V m' n| * ρ ^ n ≤ c * (|coeff₂ U m n| * ρ ^ n)) :
    nrm ρ m' V ≤ ENNReal.ofReal c * nrm ρ m U := by
  unfold nrm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h n)

theorem nrm_zero (ρ : ℝ) (m : ℕ) : nrm ρ m 0 = 0 := by
  rw [nrm_eq_pnorm, map_zero, pnorm_zero]

theorem nrm_add_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U V : Formal) :
    nrm ρ m (U + V) ≤ nrm ρ m U + nrm ρ m V := by
  simp only [nrm_eq_pnorm, map_add]
  exact pnorm_add_le hρ _ _

theorem nrm_neg (ρ : ℝ) (m : ℕ) (U : Formal) : nrm ρ m (-U) = nrm ρ m U := by
  simp only [nrm_eq_pnorm, map_neg, pnorm_neg]

theorem nrm_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U V : Formal) :
    nrm ρ m (U - V) ≤ nrm ρ m U + nrm ρ m V := by
  simp only [nrm_eq_pnorm, map_sub]
  exact pnorm_sub_le hρ _ _

theorem nrm_sum_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) {ι : Type*} (s : Finset ι) (F : ι → Formal) :
    nrm ρ m (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nrm ρ m (F i) := by
  rw [nrm_eq_pnorm, map_sum]
  exact pnorm_sum_le hρ s _

/-- The norm of a constant: `|c|` at order `0` and zero at the higher orders. -/
theorem nrm_const (ρ c : ℝ) (m : ℕ) :
    nrm ρ m (const c) = if m = 0 then ENNReal.ofReal |c| else 0 := by
  rw [nrm_eq_pnorm, coeff_const]
  split_ifs
  · exact pnorm_C ρ c
  · exact pnorm_zero ρ

theorem nrm_const_zero (ρ c : ℝ) : nrm ρ 0 (const c) = ENNReal.ofReal |c| := by
  rw [nrm_const, ite_eq_left rfl]

theorem nrm_const_succ (ρ c : ℝ) (m : ℕ) : nrm ρ (m + 1) (const c) = 0 := by
  rw [nrm_const, ite_eq_right (Nat.add_one_ne_zero m)]

/-- A constant factor comes out of the norm. -/
theorem nrm_const_mul (ρ c : ℝ) (m : ℕ) (U : Formal) :
    nrm ρ m (const c * U) = ENNReal.ofReal |c| * nrm ρ m U := by
  rw [nrm_eq_pnorm, nrm_eq_pnorm, coeff_const_mul, pnorm_C_mul]

/-- Multiplying by `y` multiplies the norm by the radius. -/
theorem nrm_Y_mul {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U : Formal) :
    nrm ρ m (Y * U) = ENNReal.ofReal ρ * nrm ρ m U := by
  rw [nrm_eq_pnorm, nrm_eq_pnorm, coeff_Y_mul, pnorm_X_mul hρ]

/-- The norm of a product: a convolution in the order `m`. -/
theorem nrm_mul_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U V : Formal) :
    nrm ρ m (U * V) ≤ ∑ p ∈ antidiagonal m, nrm ρ p.1 U * nrm ρ p.2 V := by
  rw [nrm_eq_pnorm, PowerSeries.coeff_mul]
  refine (pnorm_sum_le hρ _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact pnorm_mul_le hρ _ _

end
end Theory.DoubleSeries
