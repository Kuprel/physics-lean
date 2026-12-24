import Mathlib.Analysis.SpecialFunctions.Exponential
import math.EuclideanWordBranchedCovers
import math.EuclideanWordTorusSecond

/-!
# Branched covers of the torus: the generating functions

`EuclideanWordBranchedCovers` proves that the number `coverCount n k` of tuples
`(a, b, τ₁, …, τₖ)` of two permutations of `n` sheets and `k` transpositions with
`a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1` is `n!` times the sum of `c(δ)^k` over the Young diagrams `δ` with `n`
boxes, `c` the content. This file sums over `n`. For `0 ≤ q < 1` and every `k`,

  `∑_δ q^{|δ|} c(δ)^k = ∑_n qⁿ · coverCount n k / n!`      (`tsum_content_pow`),

where the left side runs over all Young diagrams and `|δ|` is the number of boxes. Both sides
converge absolutely (`summable_content_pow`, `summable_coverCount`). The right side is the
generating function of the covers of the torus with `k` simple branch points, each tuple with `n`
sheets weighted by `qⁿ/n!`.

For `k = 2` the left side is the sum `∑_δ c(δ)² q^{|δ|}` in the closed form of the `1/N²`
coefficient of Migdal's SU(N) torus partition function (`Strings.torusCorrection_closed`). So that
coefficient is expressed by the counts of the covers with two branch points
(`torusCorrection_eq_covers`): with `q = e^{-t/2}` and `P = φ(t/2)⁻¹`,

  `torusCorrection t = t² P ∑_n qⁿ coverCount n 2 / n! + t P² ∑_{n ≥ 1} n σ(n) qⁿ`,

and `N² (torusZSU N t - P²)` converges to this expression (`torusZSU_second_order_covers`, from
`Strings.torusZSU_second_order`). The second sum, over the divisor sums `σ(n)`, is left as it is
in `EuclideanWordTorusSecond`; no reading of it by covers is given here.

The file also sums over the number of branch points at a fixed number of sheets. For every `n`
and every real `z`,

  `∑_k (coverCount n k / n!) zᵏ/k! = ∑_δ exp (z c(δ))`      (`hasSum_coverCount_branch`),

the sum on the right over the diagrams with `n` boxes. With `z = -t/N` the right side is the sum
of the factors `exp (-t c(δ)/N)` by which the content of a diagram enters its weight in the `1/N`
expansion of the torus partition function (`EuclideanWordTorusCorrection`). No statement is made
about the sum of this identity over `n`.

Not proved here: a closed form of the generating function; the count of the connected covers,
which is what the free energy sums (their generating functions are the quasi-modular forms of
Dijkgraaf and of Kaneko and Zagier, 1995); the identification of the tuples with geometric
covering maps; and the derivation of the partition function from the gauge theory, where Migdal's
formula remains an input.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Finset

/-- The count of covers, with real values: `coverCount n k = n! · ∑_δ c(δ)^k`. -/
theorem coverCount_eq_real (n k : ℕ) :
    (coverCount n k : ℝ) =
      (n.factorial : ℝ) * ∑ δ ∈ diagrams n, (Strings.content δ : ℝ) ^ k := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (coverCount_eq n k)
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_sum, Int.cast_pow] at h
  exact h

/-- For `0 ≤ q < 1` the sum of `q^{|δ|} c(δ)^k` over all Young diagrams converges absolutely:
`|c(δ)| ≤ |δ|²`, and the moments of the number of boxes converge. -/
theorem summable_content_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun δ : Strings.Diagram => q ^ Strings.size δ * (Strings.content δ : ℝ) ^ k := by
  have hx0 : 0 < max q (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hx1 : max q (1 / 2) < 1 := max_lt hq1 (by norm_num)
  have hb : 0 < -Real.log (max q (1 / 2)) := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hM := Strings.moment_summable hb (2 * k)
  rw [neg_neg, Real.exp_log hx0] at hM
  refine Summable.of_norm_bounded hM fun δ => ?_
  have hc : |(Strings.content δ : ℝ)| ≤ (Strings.size δ : ℝ) ^ 2 := by
    exact_mod_cast Strings.abs_content_le δ
  have h1 : |(Strings.content δ : ℝ)| ^ k ≤ ((Strings.size δ : ℝ) ^ 2) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) hc k
  have h2 : q ^ Strings.size δ ≤ max q (1 / 2) ^ Strings.size δ :=
    pow_le_pow_left₀ hq0 (le_max_left _ _) _
  calc ‖q ^ Strings.size δ * (Strings.content δ : ℝ) ^ k‖
      = |(Strings.content δ : ℝ)| ^ k * q ^ Strings.size δ := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg hq0]
        exact mul_comm _ _
    _ ≤ ((Strings.size δ : ℝ) ^ 2) ^ k * max q (1 / 2) ^ Strings.size δ :=
        mul_le_mul h1 h2 (pow_nonneg hq0 _) (pow_nonneg (sq_nonneg _) _)
    _ = (Strings.size δ : ℝ) ^ (2 * k) * max q (1 / 2) ^ Strings.size δ := by rw [pow_mul]

/-- The diagrams with `n` boxes contribute `qⁿ · coverCount n k / n!` to the sum of
`q^{|δ|} c(δ)^k`. -/
theorem tsum_fiber_content_pow (q : ℝ) (n k : ℕ) :
    ∑' δ : Strings.size ⁻¹' {n}, q ^ Strings.size δ.1 * (Strings.content δ.1 : ℝ) ^ k =
      q ^ n * (coverCount n k : ℝ) / (n.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hset : (Strings.size ⁻¹' {n} : Set Strings.Diagram) = ↑(diagrams n) := by
    ext δ
    show Strings.size δ = n ↔ δ ∈ diagrams n
    exact mem_diagrams.symm
  have h1 : ∑' δ : Strings.size ⁻¹' {n}, q ^ Strings.size δ.1 * (Strings.content δ.1 : ℝ) ^ k =
      ∑' δ : Strings.size ⁻¹' {n}, q ^ n * (Strings.content δ.1 : ℝ) ^ k :=
    tsum_congr fun δ => by rw [show Strings.size δ.1 = n from δ.2]
  have h2 : ∑' δ : Strings.size ⁻¹' {n}, q ^ n * (Strings.content δ.1 : ℝ) ^ k =
      ∑' δ : (↑(diagrams n) : Set Strings.Diagram), q ^ n * (Strings.content δ.1 : ℝ) ^ k :=
    tsum_congr_set_coe (fun δ : Strings.Diagram => q ^ n * (Strings.content δ : ℝ) ^ k) hset
  have h3 : ∑' δ : (↑(diagrams n) : Set Strings.Diagram),
      q ^ n * (Strings.content δ.1 : ℝ) ^ k =
        ∑ δ ∈ diagrams n, q ^ n * (Strings.content δ : ℝ) ^ k :=
    Finset.tsum_subtype' (diagrams n) fun δ => q ^ n * (Strings.content δ : ℝ) ^ k
  refine h1.trans (h2.trans (h3.trans ?_))
  rw [← Finset.mul_sum, coverCount_eq_real, mul_div_assoc, mul_div_cancel_left₀ _ hn]

/-- **The generating function of the covers of the torus**, as a convergent sum: for
`0 ≤ q < 1` the series `∑_n qⁿ · coverCount n k / n!` converges to the sum of `q^{|δ|} c(δ)^k`
over all Young diagrams. -/
theorem hasSum_coverCount {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    HasSum (fun n : ℕ => q ^ n * (coverCount n k : ℝ) / (n.factorial : ℝ))
      (∑' δ : Strings.Diagram, q ^ Strings.size δ * (Strings.content δ : ℝ) ^ k) := by
  have h := (summable_content_pow hq0 hq1 k).hasSum.tsum_fiberwise Strings.size
  exact h.congr_fun fun n => (tsum_fiber_content_pow q n k).symm

/-- For `0 ≤ q < 1` the generating function `∑_n qⁿ · coverCount n k / n!` converges. -/
theorem summable_coverCount {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun n : ℕ => q ^ n * (coverCount n k : ℝ) / (n.factorial : ℝ) :=
  (hasSum_coverCount hq0 hq1 k).summable

/-- **The generating function of the covers of the torus.** For `0 ≤ q < 1` the sum of
`q^{|δ|} c(δ)^k` over all Young diagrams is the sum over `n` of `qⁿ/n!` times the number of
tuples `(a, b, τ₁, …, τₖ)` of two permutations of `n` sheets and `k` transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`. -/
theorem tsum_content_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑' δ : Strings.Diagram, q ^ Strings.size δ * (Strings.content δ : ℝ) ^ k =
      ∑' n : ℕ, q ^ n * (coverCount n k : ℝ) / (n.factorial : ℝ) :=
  (hasSum_coverCount hq0 hq1 k).tsum_eq.symm

/-- **The `1/N²` coefficient through covers with two branch points.** For `t > 0`, with
`q = e^{-t/2}` and Euler's `P = φ(t/2)⁻¹`, the coefficient of `1/N²` in the expansion of Migdal's
SU(N) torus partition function is
`t² P ∑_n qⁿ · coverCount n 2 / n! + t P² ∑_{n ≥ 1} n σ(n) qⁿ`: its content part is the
generating function of the tuples `(a, b, τ₁, τ₂)` with transpositions `τ₁`, `τ₂` and `a b a⁻¹ b⁻¹ τ₁ τ₂ = 1`. -/
theorem torusCorrection_eq_covers {t : ℝ} (ht : 0 < t) :
    Strings.torusCorrection t =
      t ^ 2 * (Theory.ThermalCircle.euler (t / 2))⁻¹ *
          (∑' n : ℕ, Real.exp (-(t / 2)) ^ n * (coverCount n 2 : ℝ) / (n.factorial : ℝ)) +
        t * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
            Real.exp (-(t / 2)) ^ (n : ℕ) := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : ∑' δ : Strings.Diagram,
      (Strings.content δ : ℝ) ^ 2 * Real.exp (-(t / 2)) ^ Strings.size δ =
        ∑' δ : Strings.Diagram,
          Real.exp (-(t / 2)) ^ Strings.size δ * (Strings.content δ : ℝ) ^ 2 :=
    tsum_congr fun δ => mul_comm _ _
  rw [Strings.torusCorrection_closed ht, h1, tsum_content_pow hx0 hx1 2]

/-- **The `1/N²` term of the torus partition function through covers.** For `t > 0`, with
`q = e^{-t/2}` and `P = φ(t/2)⁻¹`, Migdal's SU(N) torus partition function satisfies
`N² (torusZSU N t - P²) → t² P ∑_n qⁿ · coverCount n 2 / n! + t P² ∑_{n ≥ 1} n σ(n) qⁿ`. This is
`Strings.torusZSU_second_order` with the sum of squared contents replaced by the counts of the
tuples `(a, b, τ₁, τ₂)` with transpositions `τ₁`, `τ₂` and `a b a⁻¹ b⁻¹ τ₁ τ₂ = 1`. -/
theorem torusZSU_second_order_covers {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ 2 *
        (Strings.torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2))
      Filter.atTop
      (nhds (t ^ 2 * (Theory.ThermalCircle.euler (t / 2))⁻¹ *
          (∑' n : ℕ, Real.exp (-(t / 2)) ^ n * (coverCount n 2 : ℝ) / (n.factorial : ℝ)) +
        t * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
            Real.exp (-(t / 2)) ^ (n : ℕ))) := by
  have h := Strings.torusZSU_second_order ht
  rw [torusCorrection_eq_covers ht] at h
  exact h

/-! ## The sum over the number of branch points -/

/-- **The generating function in the number of branch points.** For `n` sheets and every real
`z`, the series `∑_k (coverCount n k / n!) zᵏ/k!` converges absolutely, and its sum is
`∑_δ exp (z c(δ))` over the diagrams with `n` boxes. -/
theorem hasSum_coverCount_branch (n : ℕ) (z : ℝ) :
    HasSum
      (fun k : ℕ => (coverCount n k : ℝ) / (n.factorial : ℝ) * (z ^ k / (k.factorial : ℝ)))
      (∑ δ ∈ diagrams n, Real.exp (z * (Strings.content δ : ℝ))) := by
  have h : HasSum
      (fun k : ℕ => ∑ δ ∈ diagrams n, (z * (Strings.content δ : ℝ)) ^ k / (k.factorial : ℝ))
      (∑ δ ∈ diagrams n, Real.exp (z * (Strings.content δ : ℝ))) := by
    refine hasSum_sum fun δ _ => ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * (Strings.content δ : ℝ))
  refine h.congr_fun fun k => ?_
  show (coverCount n k : ℝ) / (n.factorial : ℝ) * (z ^ k / (k.factorial : ℝ)) =
    ∑ δ ∈ diagrams n, (z * (Strings.content δ : ℝ)) ^ k / (k.factorial : ℝ)
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [coverCount_eq_real, mul_div_cancel_left₀ _ hn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_pow]
  ring

/-- The same identity as an equation between sums. -/
theorem tsum_coverCount_branch (n : ℕ) (z : ℝ) :
    ∑' k : ℕ, (coverCount n k : ℝ) / (n.factorial : ℝ) * (z ^ k / (k.factorial : ℝ)) =
      ∑ δ ∈ diagrams n, Real.exp (z * (Strings.content δ : ℝ)) :=
  (hasSum_coverCount_branch n z).tsum_eq

end
end Theory.EuclideanWord.Hurwitz
