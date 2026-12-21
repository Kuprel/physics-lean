import math.EuclideanWordTorusCorrection
import math.EuclideanWordTorusSecond

/-!
# Checks for the `1/N` expansion of SU(N) gauge theory on a torus

The examples compute the content of the two diagrams with two boxes, restate the identification of
row 7l's bounded Casimir term with twice the content, the transposition symmetry, the exact weight
of a pair of diagrams, the absence of a `1/N` term, the `1/N²` coefficient with its sign, and its
closed form. The axiom reports cover the main results.
-/

open Theory.EuclideanWord.Strings
open Filter Topology

/-- A row of two boxes, `(2)`, has content `0 + 1 = 1`. -/
example : content (Finsupp.single 0 2) = 1 := by
  have hs : size (Finsupp.single 0 2) = 2 := (size_single 0 2).trans (by norm_num)
  have h2 : row 2 (Finsupp.single 0 2) 2 = 0 := row_of_le _ le_rfl
  have h1 : row 2 (Finsupp.single 0 2) 1 = 0 := by
    rw [row_succ _ (by norm_num : 1 < 2), h2, Finsupp.single_eq_of_ne (show (1 : ℕ) ≠ 0 by norm_num)]
  have h0 : row 2 (Finsupp.single 0 2) 0 = 2 := by
    rw [row_succ _ (by norm_num : 0 < 2), h1, Finsupp.single_eq_same]
  rw [content, hs]
  norm_num [Finset.sum_range_succ, h0, h1]

/-- A column of two boxes, `(1, 1)`, has content `0 - 1 = -1`, the opposite of its transpose. -/
example : content (Finsupp.single 1 1) = -1 := by
  have hs : size (Finsupp.single 1 1) = 2 := (size_single 1 1).trans (by norm_num)
  have h2 : row 2 (Finsupp.single 1 1) 2 = 0 := row_of_le _ le_rfl
  have h1 : row 2 (Finsupp.single 1 1) 1 = 1 := by
    rw [row_succ _ (by norm_num : 1 < 2), h2, Finsupp.single_eq_same]
  have h0 : row 2 (Finsupp.single 1 1) 0 = 1 := by
    rw [row_succ _ (by norm_num : 0 < 2), h1, Finsupp.single_eq_of_ne (show (0 : ℕ) ≠ 1 by norm_num)]
  rw [content, hs]
  norm_num [Finset.sum_range_succ, h0, h1]

/-- Row 7l's bounded part of the Casimir is twice the content. -/
example {K : ℕ} {δ : Diagram} (hδ : Fits K δ) : rem K δ 0 = 2 * content δ :=
  rem_eq_content hδ

/-- Transposing keeps the size, reverses the content and is an involution. -/
example (δ : Diagram) : size (transpose δ) = size δ ∧ content (transpose δ) = -content δ ∧
    transpose (transpose δ) = δ :=
  ⟨size_transpose δ, content_transpose δ, transpose_transpose δ⟩

/-- The exact SU(N) weight of a pair of diagrams once `8 (|λ| + |μ|) ≤ N`. -/
example {N : ℕ} (hN : 1 ≤ N) (t : ℝ) {δ δ' : Diagram} (h8 : 8 * (size δ + size δ') ≤ N) :
    summandSU N t (δ, δ') = Real.exp (-(t / 2 * ((size δ + size δ' : ℕ) : ℝ))) *
      Real.exp (-(t * ((content δ + content δ' : ℤ) : ℝ)) / N +
        t / 2 * ((size δ : ℝ) - size δ') ^ 2 / N ^ 2) :=
  summandSU_exact hN t h8

/-- **No `1/N` term.** -/
example {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) * (torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2))
      atTop (𝓝 0) :=
  torusZSU_first_order ht

/-- **The `1/N²` term**, with the coefficient written out. -/
example {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ =>
        (N : ℝ) ^ 2 * (torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2)) atTop
      (𝓝 (∑' d : Diagram × Diagram, Real.exp (-(t / 2)) ^ (size d.1 + size d.2) *
        (t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
          t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2))) :=
  torusZSU_second_order ht

/-- The coefficient of `1/N²` is positive. -/
example {t : ℝ} (ht : 0 < t) : 0 < torusCorrection t :=
  torusCorrection_pos ht

/-- The two pieces of the coefficient. -/
example {t : ℝ} (ht : 0 < t) :
    ∑' d : Diagram × Diagram, Real.exp (-(t / 2)) ^ (size d.1 + size d.2) *
        ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 =
      2 * (∑' δ : Diagram, Real.exp (-(t / 2)) ^ size δ) *
        ∑' δ : Diagram, (content δ : ℝ) ^ 2 * Real.exp (-(t / 2)) ^ size δ :=
  pair_content_sum (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    (moment_summable (half_pos ht))

example {t : ℝ} (ht : 0 < t) :
    ∑' d : Diagram × Diagram, Real.exp (-(t / 2)) ^ (size d.1 + size d.2) *
        ((size d.1 : ℝ) - size d.2) ^ 2 =
      2 * (∑' δ : Diagram, Real.exp (-(t / 2)) ^ size δ) ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
          Real.exp (-(t / 2)) ^ (n : ℕ) :=
  pair_size_sum (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    (moment_summable (half_pos ht))

/-- **The closed form** of the coefficient, with `P = φ(t/2)⁻¹` and `σ` the divisor sum. -/
example {t : ℝ} (ht : 0 < t) :
    torusCorrection t = t ^ 2 * (Theory.ThermalCircle.euler (t / 2))⁻¹ *
        (∑' δ : Diagram, (content δ : ℝ) ^ 2 * Real.exp (-(t / 2)) ^ size δ) +
      t * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
          Real.exp (-(t / 2)) ^ (n : ℕ) :=
  torusCorrection_closed ht

/-- At `t = 1`: no `1/N` term. -/
example : Tendsto (fun N : ℕ =>
    (N : ℝ) * (torusZSU N 1 - (Theory.ThermalCircle.euler (1 / 2))⁻¹ ^ 2)) atTop (𝓝 0) :=
  torusZSU_first_order one_pos

#print axioms torusZSU_first_order
#print axioms torusZSU_second_order
#print axioms torusCorrection_pos
#print axioms torusCorrection_closed
#print axioms pair_content_sum
#print axioms pair_size_sum
#print axioms summandSU_exact
#print axioms rem_eq_content
#print axioms content_transpose
#print axioms size_variance
#print axioms hasSum_lambert_sq
