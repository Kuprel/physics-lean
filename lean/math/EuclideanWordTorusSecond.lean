import math.EuclideanWordTorusCorrection
import math.EuclideanWordTorusMoments

/-!
# The `1/N²` coefficient of the SU(N) torus partition function in closed form

`EuclideanWordTorusCorrection` proves that `N² (torusZSU N t - φ(t/2)⁻²) → torusCorrection t`, a sum
over pairs of Young diagrams `(λ, μ)` with `q = e^{-t/2}`:

  `torusCorrection t = ∑_{λ,μ} q^{|λ|+|μ|} (t² (c(λ)+c(μ))²/2 + t (|λ|-|μ|)²/2)`.

This file sums the pairs. With `P = ∑_λ q^{|λ|} = φ(t/2)⁻¹` (Euler's product):

* `∑_{λ,μ} q^{|λ|+|μ|} (c(λ)+c(μ))² = 2 P ∑_λ c(λ)² q^{|λ|}` (`pair_content_sum`): the cross term
  is `2 (∑_λ c(λ) q^{|λ|})² = 0`, since transposing reverses the content;
* `∑_{λ,μ} q^{|λ|+|μ|} (|λ|-|μ|)² = 2 P² ∑_{n ≥ 1} n σ(n) qⁿ` (`pair_size_sum`), where `σ(n)` is
  the sum of the divisors of `n`. The series `∑ n σ(n) qⁿ` is the variance of the number of boxes
  of a diagram drawn with probability `q^{|λ|}/P`. It is computed column by column in
  `EuclideanWordTorusMoments` and summed by Lambert's series;

hence (`torusCorrection_closed`)

  `torusCorrection t = t² φ(t/2)⁻¹ ∑_λ c(λ)² q^{|λ|} + t φ(t/2)⁻² ∑_{n ≥ 1} n σ(n) qⁿ`.

The content sum `∑_λ c(λ)² q^{|λ|}` is left as it stands: no closed form for it is proved here.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Finset

/-- A sum over pairs of a product of absolutely summable families is the product of the sums. -/
theorem hasSum_mul_pair {f g : Diagram → ℝ} (hf : Summable fun δ => ‖f δ‖)
    (hg : Summable fun δ => ‖g δ‖) :
    HasSum (fun d : Diagram × Diagram => f d.1 * g d.2) ((∑' δ, f δ) * ∑' δ, g δ) := by
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  exact (summable_mul_of_summable_norm hf hg).hasSum

section Pairs

variable {x : ℝ}

/-- The sum over pairs of diagrams of `x^{|λ|+|μ|} (a (c(λ)+c(μ))²/2 + b (|λ|-|μ|)²/2)`. -/
theorem pair_correction_sum (a b : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
        (a * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
          b * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) =
      a * (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) +
        b * (∑' δ : Diagram, x ^ size δ) ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
  have hw0 : ∀ δ : Diagram, 0 ≤ x ^ size δ := fun δ => pow_nonneg hx0 _
  have hc : ∀ δ : Diagram, |(content δ : ℝ)| ≤ (size δ : ℝ) ^ 2 := fun δ => by
    exact_mod_cast abs_content_le δ
  have nw : Summable fun δ : Diagram => ‖x ^ size δ‖ :=
    summable_norm_of_le (hM 0) fun δ => le_of_eq (by rw [pow_zero, one_mul, abs_of_nonneg (hw0 δ)])
  have ns : Summable fun δ : Diagram => ‖(size δ : ℝ) * x ^ size δ‖ :=
    summable_norm_of_le (hM 1) fun δ => le_of_eq (by
      rw [pow_one, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw0 δ))])
  have ns2 : Summable fun δ : Diagram => ‖(size δ : ℝ) ^ 2 * x ^ size δ‖ :=
    summable_norm_of_le (hM 2) fun δ => le_of_eq (abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 δ)))
  have nc : Summable fun δ : Diagram => ‖(content δ : ℝ) * x ^ size δ‖ :=
    summable_norm_of_le (hM 2) fun δ => by
      rw [abs_mul, abs_of_nonneg (hw0 δ)]
      exact mul_le_mul_of_nonneg_right (hc δ) (hw0 δ)
  have nc2 : Summable fun δ : Diagram => ‖(content δ : ℝ) ^ 2 * x ^ size δ‖ :=
    summable_norm_of_le (hM 4) fun δ => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 δ))]
      have h1 : (content δ : ℝ) ^ 2 ≤ (size δ : ℝ) ^ 4 := by
        have h2 : (content δ : ℝ) ^ 2 = |(content δ : ℝ)| ^ 2 := (sq_abs _).symm
        rw [h2, show (size δ : ℝ) ^ 4 = ((size δ : ℝ) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc δ) 2
      exact mul_le_mul_of_nonneg_right h1 (hw0 δ)
  have k1 := hasSum_mul_pair nc2 nw
  have k2 := hasSum_mul_pair nc nc
  have k3 := hasSum_mul_pair nw nc2
  have k4 := hasSum_mul_pair ns2 nw
  have k5 := hasSum_mul_pair ns ns
  have k6 := hasSum_mul_pair nw ns2
  have total : HasSum (fun d : Diagram × Diagram => x ^ (size d.1 + size d.2) *
      (a * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
        b * ((size d.1 : ℝ) - size d.2) ^ 2 / 2))
      (a / 2 * ((∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) *
          (∑' δ : Diagram, x ^ size δ) +
        2 * ((∑' δ : Diagram, (content δ : ℝ) * x ^ size δ) *
          (∑' δ : Diagram, (content δ : ℝ) * x ^ size δ)) +
        (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ)) +
      b / 2 * ((∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) * (∑' δ : Diagram, x ^ size δ) -
        2 * ((∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) *
          (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ)) +
        (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ))) := by
    refine ((((k1.add (k2.mul_left 2)).add k3).mul_left (a / 2)).add
      (((k4.sub (k5.mul_left 2)).add k6).mul_left (b / 2))).congr_fun fun d => ?_
    rw [pow_add]
    push_cast
    ring
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hPpos : 0 < ∑' δ : Diagram, x ^ size δ :=
    hP.tsum_pos hw0 0 (by rw [size_zero, pow_zero]; exact one_pos)
  have hP2 : (∑' δ : Diagram, x ^ size δ) ^ 2 * ((∑' δ : Diagram, x ^ size δ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hPpos.ne')
  have hvar := (size_variance hx0 hx1 hM).unique (hasSum_lambert_sq hx0 hx1)
  have hvar' : (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
      (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2 = (∑' δ : Diagram, x ^ size δ) ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
    rw [← hvar]
    linear_combination (-((∑' δ : Diagram, x ^ size δ) *
      (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
        (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2)) * hP2
  rw [total.tsum_eq, content_moment_zero x]
  linear_combination b * hvar'

/-- **The content term.** `∑_{λ,μ} x^{|λ|+|μ|} (c(λ)+c(μ))² = 2 P ∑_λ c(λ)² x^{|λ|}`. -/
theorem pair_content_sum (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
        ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 =
      2 * (∑' δ : Diagram, x ^ size δ) * ∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ := by
  calc ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
        ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2
      = ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
          (2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
            0 * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) := tsum_congr fun d => by ring
    _ = 2 * (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) +
          0 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
            ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) :=
        pair_correction_sum 2 0 hx0 hx1 hM
    _ = 2 * (∑' δ : Diagram, x ^ size δ) * ∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ := by
        ring

/-- **The size term.** `∑_{λ,μ} x^{|λ|+|μ|} (|λ|-|μ|)² = 2 P² ∑_{n ≥ 1} n σ(n) xⁿ`. -/
theorem pair_size_sum (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) * ((size d.1 : ℝ) - size d.2) ^ 2 =
      2 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
  calc ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) * ((size d.1 : ℝ) - size d.2) ^ 2
      = ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
          (0 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
            2 * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) := tsum_congr fun d => by ring
    _ = 0 * (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) +
          2 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
            ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) :=
        pair_correction_sum 0 2 hx0 hx1 hM
    _ = 2 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
        ring

end Pairs

/-- **The `1/N²` coefficient in closed form.** For `t > 0`, with `q = e^{-t/2}` and Euler's
`P = φ(t/2)⁻¹ = ∑_λ q^{|λ|}`,
`torusCorrection t = t² P ∑_λ c(λ)² q^{|λ|} + t P² ∑_{n ≥ 1} n σ(n) qⁿ`. -/
theorem torusCorrection_closed {t : ℝ} (ht : 0 < t) :
    torusCorrection t = t ^ 2 * (ThermalCircle.euler (t / 2))⁻¹ *
        (∑' δ : Diagram, (content δ : ℝ) ^ 2 * Real.exp (-(t / 2)) ^ size δ) +
      t * (ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
          Real.exp (-(t / 2)) ^ (n : ℕ) := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [torusCorrection, pair_correction_sum (t ^ 2) t hx0 hx1 (moment_summable (half_pos ht)),
    diagrams_euler (half_pos ht)]

end
end Theory.EuclideanWord.Strings
