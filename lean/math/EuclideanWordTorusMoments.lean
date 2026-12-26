import math.EuclideanWordBosons
import math.EuclideanWordTorusContent
import math.EuclideanWordTorusExpansion

/-!
# Moments of the number of boxes and of the content

Weight each Young diagram `δ` by `x^{|δ|}` with `0 ≤ x < 1`, and write `P = ∑_δ x^{|δ|}`. This
file computes the sums needed for the closed form of the `1/N²` coefficient of the SU(N) torus
partition function.

* The content averages to zero: `∑_δ c(δ) x^{|δ|} = 0` (`content_moment_zero`), because
  transposing a diagram keeps its size and reverses the sign of its content.
* The variance of the number of boxes:
  `P ∑_δ |δ|² x^{|δ|} - (∑_δ |δ| x^{|δ|})² = P² ∑_{k ≥ 1} k² x^k / (1 - x^k)²` (`size_variance`).
  In the encoding by column heights, `|δ| = ∑_j (j + 1) δ_j`, and the column counts `δ_j` are
  independent under the weight `x^{|δ|}`. The proof needs only the shift `δ ↦ δ + e_j`, which adds
  a column of height `j + 1` (`tsum_shift`): it gives `∑_δ δ_j x^{|δ|} = y (1 - y)⁻¹ P` with
  `y = x^{j+1}` (`col_moment`) and the mixed moment `∑_δ |δ| δ_j x^{|δ|}` (`size_col_moment`).
  Summing over `j` (`hasSum_cols`) gives the two moments of `|δ|`.
* Lambert's series: `∑_{k ≥ 1} k² x^k / (1 - x^k)² = ∑_{n ≥ 1} n σ(n) xⁿ` (`hasSum_lambert_sq`),
  where `σ(n)` is the sum of the divisors of `n`: expand `x^k/(1 - x^k)² = ∑_m m x^{km}` and
  regroup the pairs `(k, m)` by `n = km`.

The moment hypotheses `hM` (summability of `|δ|^k x^{|δ|}`) are discharged for `x = e^{-b}`,
`b > 0`, by `moment_summable`.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat

/-! ## Summability -/

/-- Every column count is at most the number of boxes. -/
theorem col_le_size (δ : Diagram) (j : ℕ) : δ j ≤ size δ := by
  by_cases h : δ j = 0
  · rw [h]
    exact Nat.zero_le _
  · have hle : δ j * (j + 1) ≤ size δ :=
      Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h)
    have h2 : δ j * 1 ≤ δ j * (j + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- The moments `∑_δ |δ|^k e^{-b|δ|}` converge for `b > 0`. -/
theorem moment_summable {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Summable fun δ : Diagram => (size δ : ℝ) ^ k * Real.exp (-b) ^ size δ := by
  have h0 : 0 ≤ Real.exp (-(b / 4)) := (Real.exp_pos _).le
  have h1 : Real.exp (-(b / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable fun δ : Diagram => Real.exp (-(2 * b / 8 * (size δ : ℝ))) := by
    refine (diagram_summable h0 h1).congr fun δ => ?_
    rw [← Real.exp_natCast_mul, show (size δ : ℝ) * -(b / 4) = -(2 * b / 8 * (size δ : ℝ)) by ring]
  have h := summable_pow_mul_exp (n := size) (by linarith : (0 : ℝ) < 2 * b) hsum k (a := b)
    (by linarith)
  refine h.congr fun δ => ?_
  rw [← Real.exp_natCast_mul, show (size δ : ℝ) * -b = -(b * (size δ : ℝ)) by ring]

section Moments

variable {x : ℝ}

theorem summable_norm_of_le {f : Diagram → ℝ} {k : ℕ}
    (hM : Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ)
    (h : ∀ δ, |f δ| ≤ (size δ : ℝ) ^ k * x ^ size δ) : Summable fun δ => ‖f δ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun δ => (Real.norm_eq_abs _).le.trans (h δ))
    hM

theorem summable_of_le {f : Diagram → ℝ} {k : ℕ}
    (hM : Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ)
    (h : ∀ δ, |f δ| ≤ (size δ : ℝ) ^ k * x ^ size δ) : Summable f :=
  (summable_norm_of_le hM h).of_norm

theorem abs_col_le (hx0 : 0 ≤ x) (j : ℕ) (δ : Diagram) :
    |(δ j : ℝ) * x ^ size δ| ≤ (size δ : ℝ) ^ 1 * x ^ size δ := by
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)), pow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast col_le_size δ j) (pow_nonneg hx0 _)

theorem abs_size_col_le (hx0 : 0 ≤ x) (j : ℕ) (δ : Diagram) :
    |(δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)| ≤ (size δ : ℝ) ^ 2 * x ^ size δ := by
  have hs : (0 : ℝ) ≤ size δ := Nat.cast_nonneg _
  have hw : 0 ≤ x ^ size δ := pow_nonneg hx0 _
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs hw)), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast col_le_size δ j) (mul_nonneg hs hw)

/-! ## Adding a column -/

/-- Adding a column of height `j + 1` is a bijection onto the diagrams with such a column. -/
theorem tsum_shift (j : ℕ) {g : Diagram → ℝ} (hg : ∀ δ : Diagram, δ j = 0 → g δ = 0) :
    ∑' δ : Diagram, g (δ + Finsupp.single j 1) = ∑' δ, g δ := by
  refine (add_left_injective (Finsupp.single j 1)).tsum_eq fun δ hδ => ?_
  have h : δ j ≠ 0 := fun h => (Function.mem_support.mp hδ) (hg δ h)
  exact ⟨δ - Finsupp.single j 1,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))⟩

theorem shift_col (δ : Diagram) (j : ℕ) :
    (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) = (δ j : ℝ) + 1 := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]

theorem shift_size (δ : Diagram) (j : ℕ) :
    size (δ + Finsupp.single j 1) = size δ + (j + 1) := by
  rw [size_add, size_single, one_mul]

theorem solve_first {E P y : ℝ} (hy : y < 1) (h : E = y * E + y * P) :
    E = y * (1 - y)⁻¹ * P := by
  have hu : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  linear_combination (1 - y)⁻¹ * h - E * hu

theorem solve_second {G M E P y k : ℝ} (hy : y < 1) (hE : E = y * (1 - y)⁻¹ * P)
    (h : G = y * G + y * M + y * k * E + y * k * P) :
    G = y * (1 - y)⁻¹ * M + k * (y * ((1 - y)⁻¹) ^ 2) * P := by
  have hu : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  linear_combination (1 - y)⁻¹ * h + (1 - y)⁻¹ * y * k * hE +
    (-G - (1 - y)⁻¹ * y * k * P) * hu

/-- The mean column count: `∑_δ δ_j x^{|δ|} = y (1 - y)⁻¹ P` with `y = x^{j+1}`. -/
theorem col_moment (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) (j : ℕ) :
    ∑' δ : Diagram, (δ j : ℝ) * x ^ size δ =
      x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹ * ∑' δ : Diagram, x ^ size δ := by
  have hy1 : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hE : Summable fun δ : Diagram => (δ j : ℝ) * x ^ size δ :=
    summable_of_le (hM 1) (abs_col_le hx0 j)
  have hshift : ∑' δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      x ^ size (δ + Finsupp.single j 1) = ∑' δ : Diagram, (δ j : ℝ) * x ^ size δ :=
    tsum_shift j (g := fun δ => (δ j : ℝ) * x ^ size δ) fun δ h => by
      simp only [h, Nat.cast_zero, zero_mul]
  have e1 : ∀ δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      x ^ size (δ + Finsupp.single j 1) =
        x ^ (j + 1) * ((δ j : ℝ) * x ^ size δ) + x ^ (j + 1) * x ^ size δ := by
    intro δ
    rw [shift_col, shift_size, pow_add]
    ring
  rw [tsum_congr e1, (hE.mul_left _).tsum_add (hP.mul_left _), tsum_mul_left,
    tsum_mul_left] at hshift
  exact solve_first hy1 hshift.symm

/-- The mixed moment `∑_δ δ_j |δ| x^{|δ|}`. -/
theorem size_col_moment (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) (j : ℕ) :
    ∑' δ : Diagram, (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) =
      x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹ * ∑' δ : Diagram, (size δ : ℝ) * x ^ size δ +
        ((j : ℝ) + 1) * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2) *
          ∑' δ : Diagram, x ^ size δ := by
  have hy1 : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hE : Summable fun δ : Diagram => (δ j : ℝ) * x ^ size δ :=
    summable_of_le (hM 1) (abs_col_le hx0 j)
  have hG : Summable fun δ : Diagram => (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) :=
    summable_of_le (hM 2) (abs_size_col_le hx0 j)
  have hS : Summable fun δ : Diagram => (size δ : ℝ) * x ^ size δ :=
    (hM 1).congr fun δ => by rw [pow_one]
  have hshift : ∑' δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      ((size (δ + Finsupp.single j 1) : ℝ) * x ^ size (δ + Finsupp.single j 1)) =
        ∑' δ : Diagram, (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) :=
    tsum_shift j (g := fun δ => (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)) fun δ h => by
      simp only [h, Nat.cast_zero, zero_mul]
  have hsum : HasSum (fun δ : Diagram => x ^ (j + 1) * ((δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)) +
      x ^ (j + 1) * ((size δ : ℝ) * x ^ size δ) +
        x ^ (j + 1) * ((j : ℝ) + 1) * ((δ j : ℝ) * x ^ size δ) +
          x ^ (j + 1) * ((j : ℝ) + 1) * x ^ size δ)
      (x ^ (j + 1) * ∑' δ : Diagram, (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) +
        x ^ (j + 1) * ∑' δ : Diagram, (size δ : ℝ) * x ^ size δ +
          x ^ (j + 1) * ((j : ℝ) + 1) * ∑' δ : Diagram, (δ j : ℝ) * x ^ size δ +
            x ^ (j + 1) * ((j : ℝ) + 1) * ∑' δ : Diagram, x ^ size δ) :=
    (((hG.hasSum.mul_left _).add (hS.hasSum.mul_left _)).add (hE.hasSum.mul_left _)).add
      (hP.hasSum.mul_left _)
  have e1 : ∀ δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      ((size (δ + Finsupp.single j 1) : ℝ) * x ^ size (δ + Finsupp.single j 1)) =
        x ^ (j + 1) * ((δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)) +
          x ^ (j + 1) * ((size δ : ℝ) * x ^ size δ) +
            x ^ (j + 1) * ((j : ℝ) + 1) * ((δ j : ℝ) * x ^ size δ) +
              x ^ (j + 1) * ((j : ℝ) + 1) * x ^ size δ := by
    intro δ
    rw [shift_col, shift_size, pow_add]
    push_cast
    ring
  rw [tsum_congr e1, hsum.tsum_eq] at hshift
  exact solve_second hy1 (col_moment hx0 hx1 hM j) (k := (j : ℝ) + 1)
    (M := ∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) (by linear_combination -hshift)

/-! ## Summing over the columns -/

/-- The family `(j + 1) δ_j h(δ)`, whose sum over `j` is `|δ| h(δ)`. -/
def colWeight (h : Diagram → ℝ) (p : Diagram × ℕ) : ℝ :=
  ((p.2 : ℝ) + 1) * ((p.1 p.2 : ℝ) * h p.1)

theorem colWeight_fiber (h : Diagram → ℝ) (δ : Diagram) :
    HasSum (fun j => colWeight h (δ, j)) ((size δ : ℝ) * h δ) := by
  have e : (size δ : ℝ) * h δ = ∑ j ∈ δ.support, colWeight h (δ, j) := by
    rw [size, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [colWeight]
    push_cast
    ring
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [colWeight, Finsupp.notMem_support_iff.mp hj, Nat.cast_zero, zero_mul, mul_zero]

/-- Summing a weight against `|δ| = ∑_j (j + 1) δ_j` column by column. -/
theorem hasSum_cols {h : Diagram → ℝ} (h0 : ∀ δ, 0 ≤ h δ)
    (hs : Summable fun δ => (size δ : ℝ) * h δ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * ∑' δ : Diagram, (δ j : ℝ) * h δ)
      (∑' δ : Diagram, (size δ : ℝ) * h δ) := by
  have hf0 : 0 ≤ colWeight h := fun p =>
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (h0 _))
  have hsum : Summable (colWeight h) :=
    (summable_prod_of_nonneg hf0).mpr ⟨fun δ => (colWeight_fiber h δ).summable,
      hs.congr fun δ => ((colWeight_fiber h δ).tsum_eq).symm⟩
  have hA : HasSum (colWeight h) (∑' δ : Diagram, (size δ : ℝ) * h δ) := by
    rw [(hsum.hasSum.prod_fiberwise (colWeight_fiber h)).tsum_eq]
    exact hsum.hasSum
  have hB : HasSum (fun p : ℕ × Diagram => colWeight h p.swap)
      (∑' δ : Diagram, (size δ : ℝ) * h δ) :=
    (Equiv.prodComm ℕ Diagram).hasSum_iff.mpr hA
  refine (hB.prod_fiberwise fun j => (hsum.prod_symm.prod_factor j).hasSum).congr_fun
    fun j => ?_
  rw [← tsum_mul_left]
  rfl

/-! ## The variance of the number of boxes -/

/-- **The variance of the number of boxes.** With `P = ∑_δ x^{|δ|}` and `y_j = x^{j+1}`, the series
`∑_{j ≥ 0} (j + 1)² y_j (1 - y_j)⁻²` converges to `(P ∑_δ |δ|² x^{|δ|} - (∑_δ |δ| x^{|δ|})²) / P²`. -/
theorem size_variance (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2))
      (((∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
        (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2) /
          (∑' δ : Diagram, x ^ size δ) ^ 2) := by
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hPpos : 0 < ∑' δ : Diagram, x ^ size δ :=
    hP.tsum_pos (fun δ => pow_nonneg hx0 _) 0 (by rw [size_zero, pow_zero]; exact one_pos)
  have hPinv : (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, x ^ size δ)⁻¹ = 1 :=
    mul_inv_cancel₀ hPpos.ne'
  have hS : Summable fun δ : Diagram => (size δ : ℝ) * x ^ size δ :=
    (hM 1).congr fun δ => by rw [pow_one]
  have hS2 : Summable fun δ : Diagram => (size δ : ℝ) * ((size δ : ℝ) * x ^ size δ) :=
    (hM 2).congr fun δ => by ring
  have h1 := hasSum_cols (h := fun δ => x ^ size δ) (fun δ => pow_nonneg hx0 _) hS
  have h2 := hasSum_cols (h := fun δ => (size δ : ℝ) * x ^ size δ)
    (fun δ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) hS2
  have e2 : ∑' δ : Diagram, (size δ : ℝ) * ((size δ : ℝ) * x ^ size δ) =
      ∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ := tsum_congr fun δ => by ring
  rw [e2] at h2
  simp only [col_moment hx0 hx1 hM, size_col_moment hx0 hx1 hM] at h1 h2
  -- the mean column counts give `∑_j (j + 1) y_j (1 - y_j)⁻¹ = M₁ / P`
  have hA : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹))
      ((∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) * (∑' δ : Diagram, x ^ size δ)⁻¹) := by
    refine (h1.mul_right (∑' δ : Diagram, x ^ size δ)⁻¹).congr_fun fun j => ?_
    linear_combination (-(((j : ℝ) + 1) * (x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹))) * hPinv
  have hB := (h2.sub (hA.mul_left (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ))).mul_right
    (∑' δ : Diagram, x ^ size δ)⁻¹
  have hval : ((∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
      (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2) / (∑' δ : Diagram, x ^ size δ) ^ 2 =
        ((∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
          (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) *
            ((∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) * (∑' δ : Diagram, x ^ size δ)⁻¹)) *
          (∑' δ : Diagram, x ^ size δ)⁻¹ := by
    rw [div_eq_mul_inv, ← inv_pow]
    linear_combination ((∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) *
      (∑' δ : Diagram, x ^ size δ)⁻¹) * hPinv
  rw [hval]
  refine hB.congr_fun fun j => ?_
  linear_combination (-(((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2))) * hPinv

end Moments

/-! ## Lambert's series -/

/-- The family `k² m x^{km}` over pairs of positive integers. -/
def lambertWeight (x : ℝ) (c : ℕ+ × ℕ+) : ℝ :=
  ((c.1 : ℕ) : ℝ) ^ 2 * ((c.2 : ℕ) : ℝ) * x ^ ((c.1 : ℕ) * (c.2 : ℕ))

theorem lambertWeight_nonneg {x : ℝ} (hx0 : 0 ≤ x) (c : ℕ+ × ℕ+) : 0 ≤ lambertWeight x c :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hx0 _)

/-- Summing over `m`: `∑_m k² m x^{km} = k² x^k (1 - x^k)⁻²`. -/
theorem lambertWeight_fiber {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ+) :
    HasSum (fun m : ℕ+ => lambertWeight x (k, m))
      (((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2)) := by
  have hr0 : 0 ≤ x ^ (k : ℕ) := pow_nonneg hx0 _
  have hr1 : x ^ (k : ℕ) < 1 := pow_lt_one₀ hx0 hx1 k.ne_zero
  have hr : ‖x ^ (k : ℕ)‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h' : HasSum (fun m : ℕ+ => ((m : ℕ) : ℝ) * (x ^ (k : ℕ)) ^ (m : ℕ))
      (x ^ (k : ℕ) / (1 - x ^ (k : ℕ)) ^ 2) := by
    have h0 : HasSum (fun n : ℕ => (n : ℝ) * (x ^ (k : ℕ)) ^ n)
        (x ^ (k : ℕ) / (1 - x ^ (k : ℕ)) ^ 2 + ((0 : ℕ) : ℝ) * (x ^ (k : ℕ)) ^ 0) := by
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact h
    exact (hasSum_pnat_iff (f := fun n : ℕ => (n : ℝ) * (x ^ (k : ℕ)) ^ n)).mpr h0
  rw [show ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2) =
    ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) / (1 - x ^ (k : ℕ)) ^ 2) by rw [div_eq_mul_inv, inv_pow]]
  refine (h'.mul_left (((k : ℕ) : ℝ) ^ 2)).congr_fun fun m => ?_
  dsimp only [lambertWeight]
  rw [pow_mul]
  ring

theorem lambert_fiber_summable {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun k : ℕ+ => ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2) := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have hg := ((summable_pow_mul_geometric_of_norm_lt_one 2 hx).comp_injective
    PNat.coe_injective).mul_right (((1 - x)⁻¹) ^ 2)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hx0 _) (sq_nonneg _)))
    (fun k => ?_) hg
  · have hk : x ^ (k : ℕ) ≤ x := pow_le_of_le_one hx0 hx1.le k.ne_zero
    have hc : (1 - x ^ (k : ℕ))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hc0 : 0 ≤ (1 - x ^ (k : ℕ))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le))
    have hc2 : ((1 - x ^ (k : ℕ))⁻¹) ^ 2 ≤ ((1 - x)⁻¹) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have ha : 0 ≤ ((k : ℕ) : ℝ) ^ 2 * x ^ (k : ℕ) := mul_nonneg (sq_nonneg _) (pow_nonneg hx0 _)
    show ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2) ≤
      ((k : ℕ) : ℝ) ^ 2 * x ^ (k : ℕ) * ((1 - x)⁻¹) ^ 2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hc2 ha

/-- Summing over the divisor pairs of `n`: `∑_{km = n} k² m xⁿ = n σ(n) xⁿ`. -/
theorem lambertWeight_divisors (x : ℝ) (n : ℕ+) :
    HasSum (fun y : Nat.divisorsAntidiagonal (n : ℕ) =>
        lambertWeight x (sigmaAntidiagonalEquivProd ⟨n, y⟩))
      (((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ)) := by
  have hsum : ∑ y : Nat.divisorsAntidiagonal (n : ℕ),
      lambertWeight x (sigmaAntidiagonalEquivProd ⟨n, y⟩) =
        ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
    have e1 : ∀ y : Nat.divisorsAntidiagonal (n : ℕ),
        lambertWeight x (sigmaAntidiagonalEquivProd ⟨n, y⟩) =
          (y.1.1 : ℝ) ^ 2 * (y.1.2 : ℝ) * x ^ (y.1.1 * y.1.2) :=
      fun _ => rfl
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_coe_sort (Nat.divisorsAntidiagonal (n : ℕ))
      (fun y : ℕ × ℕ => (y.1 : ℝ) ^ 2 * (y.2 : ℝ) * x ^ (y.1 * y.2))]
    have e2 : ∀ y ∈ Nat.divisorsAntidiagonal (n : ℕ),
        (y.1 : ℝ) ^ 2 * (y.2 : ℝ) * x ^ (y.1 * y.2) =
          ((n : ℕ) : ℝ) * x ^ (n : ℕ) * (y.1 : ℝ) := by
      intro y hy
      obtain ⟨h1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hy
      have hn : ((n : ℕ) : ℝ) = (y.1 : ℝ) * y.2 := by exact_mod_cast h1.symm
      rw [h1, hn]
      ring
    have e3 : ∑ y ∈ Nat.divisorsAntidiagonal (n : ℕ), (y.1 : ℝ) =
        (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℝ)), ArithmeticFunction.sigma_one_apply,
        Nat.cast_sum]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e3]
    ring
  rw [← hsum]
  exact hasSum_fintype _

/-- **Lambert's series.** `∑_{j ≥ 0} (j + 1)² y_j (1 - y_j)⁻² = ∑_{n ≥ 1} n σ(n) xⁿ` with
`y_j = x^{j+1}`, where `σ(n)` is the sum of the divisors of `n`. -/
theorem hasSum_lambert_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2))
      (∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ)) := by
  have hsum : Summable (lambertWeight x) :=
    (summable_prod_of_nonneg (lambertWeight_nonneg hx0)).mpr
      ⟨fun k => (lambertWeight_fiber hx0 hx1 k).summable,
        (lambert_fiber_summable hx0 hx1).congr fun k =>
          ((lambertWeight_fiber hx0 hx1 k).tsum_eq).symm⟩
  have h1 : HasSum (fun k : ℕ+ => ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2))
      (∑' c, lambertWeight x c) :=
    hsum.hasSum.prod_fiberwise (lambertWeight_fiber hx0 hx1)
  have h2 : HasSum
      (fun n : ℕ+ => ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ))
      (∑' c, lambertWeight x c) :=
    HasSum.sigma ((sigmaAntidiagonalEquivProd.hasSum_iff).mpr hsum.hasSum)
      (lambertWeight_divisors x)
  rw [h2.tsum_eq]
  have h3 := (hasSum_pnat_iff_hasSum_succ
    (f := fun k : ℕ => (k : ℝ) ^ 2 * (x ^ k * ((1 - x ^ k)⁻¹) ^ 2))).mp h1
  refine h3.congr_fun fun j => ?_
  show ((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2) =
    ((j + 1 : ℕ) : ℝ) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2)
  rw [Nat.cast_add_one]

/-! ## The mean content -/

/-- **The content averages to zero**: transposing keeps the size and reverses the content. -/
theorem content_moment_zero (x : ℝ) :
    ∑' δ : Diagram, (content δ : ℝ) * x ^ size δ = 0 := by
  have h := transposeEquiv.tsum_eq fun δ => (content δ : ℝ) * x ^ size δ
  have h2 : ∑' δ, (fun δ => (content δ : ℝ) * x ^ size δ) (transposeEquiv δ) =
      -∑' δ : Diagram, (content δ : ℝ) * x ^ size δ := by
    rw [← tsum_neg]
    refine tsum_congr fun δ => ?_
    show (content (transpose δ) : ℝ) * x ^ size (transpose δ) = -((content δ : ℝ) * x ^ size δ)
    rw [content_transpose, size_transpose]
    push_cast
    ring
  linarith

end
end Theory.EuclideanWord.Strings
