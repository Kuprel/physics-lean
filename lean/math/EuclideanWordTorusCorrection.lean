import math.EuclideanWordSUStrings
import math.EuclideanWordTorusContent
import math.EuclideanWordTorusExpansion

/-!
# SU(N) gauge theory on a torus: no `1/N` term, and the `1/N²` term

Row 7n proved that Migdal's torus partition function of SU(N) Yang–Mills theory,
`torusZSU N t = ∑_w e^{-t C₂(w)/(2N)}` with `t = λ · area`, converges to
`Z_∞(t) = φ(t/2)⁻²` as `N → ∞`. This file finds the next two terms of the expansion in `1/N`.

Write a highest weight with zero last entry relative to its middle row, as in row 7n: two Young
diagrams `λ, μ`. For `8(|λ| + |μ|) ≤ N` both fit beside the middle row, and the SU(N) Casimir is
exactly

  `C₂ = N(|λ| + |μ|) + 2c(λ) + 2c(μ) - (|λ| - |μ|)²/N`,

where `c(λ)` is the content of `λ`, the sum over its boxes of the column index minus the row index
(`summandSU_exact`). So with `q = e^{-t/2}` the weight of the pair is
`q^{|λ|+|μ|} e^{-t(c(λ)+c(μ))/N + t(|λ|-|μ|)²/(2N²)}`.

* **No `1/N` term** (`torusZSU_first_order`): for `t > 0`, `N (torusZSU N t - Z_∞(t)) → 0`. The
  coefficient of `1/N` would be `-t ∑ (c(λ)+c(μ)) q^{|λ|+|μ|}`, which vanishes because transposing
  both diagrams keeps the sizes and reverses the sign of the contents.
* **The `1/N²` term** (`torusZSU_second_order`): for `t > 0`,
  `N² (torusZSU N t - Z_∞(t)) → torusCorrection t`, where

    `torusCorrection t = ∑_{λ,μ} q^{|λ|+|μ|} (t² (c(λ)+c(μ))²/2 + t (|λ|-|μ|)²/2)`,

  and `torusCorrection t > 0` (`torusCorrection_pos`).

The proof is dominated convergence for sums: the analytic estimates are in
`EuclideanWordTorusExpansion`, the content and the transposition in `EuclideanWordTorusContent`,
and the uniform bound `e^{-t(|λ|+|μ|)/4}` is row 7n's `summandSU_le`.

Migdal's formula and Weyl's classification remain inputs, as in rows 7l and 7n. The closed form
`torusCorrection t = t² φ(t/2)⁻¹ ∑_λ c(λ)² q^{|λ|} + t φ(t/2)⁻² ∑_{n ≥ 1} n σ(n) qⁿ` is proved in
`EuclideanWordTorusSecond`. The terms beyond `1/N²` are in `EuclideanWordTorusSeries`, and
`EuclideanWordTorusGrossTaylor` writes every coefficient through counts of tuples of permutations,
the algebraic form of Gross and Taylor's branched covers. Not proved: the passage from those
tuples to covering maps, and the analogous expansion for U(N).
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## The weight of a pair of diagrams -/

/-- **The SU(N) weight of a pair of diagrams.** If `8(|λ| + |μ|) ≤ N`, the weight of the pair
`(λ, μ)` in Migdal's sum is `e^{-t(|λ|+|μ|)/2} e^{-t(c(λ)+c(μ))/N + t(|λ|-|μ|)²/(2N²)}`. -/
theorem summandSU_exact {N : ℕ} (hN : 1 ≤ N) (t : ℝ) {δ δ' : Diagram}
    (h8 : 8 * (size δ + size δ') ≤ N) :
    summandSU N t (δ, δ') = Real.exp (-(t / 2 * ((size δ + size δ' : ℕ) : ℝ))) *
      Real.exp (-(t * ((content δ + content δ' : ℤ) : ℝ)) / N +
        t / 2 * ((size δ : ℝ) - size δ') ^ 2 / N ^ 2) := by
  have hu : size δ ≤ up N := by unfold up; omega
  have hd : size δ' ≤ down N := by unfold down; omega
  have hf1 : Fits (up N) δ := fits_mono (fits_size δ) hu
  have hf2 : Fits (down N) δ' := fits_mono (fits_size δ') hd
  rw [summandSU_of_fits hf1 hf2, ← Real.exp_add]
  have hcas := casimir_assemble_norm (up N) (down N) 0 δ δ'
  have hsum := sum_assemble (up N) (down N) 0 δ δ'
  rw [up_down hN, rows_size_int hf1, rows_size_int hf2, neg_zero, rem_eq_content hf1,
    rem_eq_content hf2] at hcas
  rw [up_down hN, rows_size_int hf1, rows_size_int hf2] at hsum
  rw [casimirSUseq, hcas, hsum]
  congr 1
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
  push_cast
  linear_combination (-(t / 2 * ((size δ : ℝ) + size δ'))) * hNN

theorem majorantSU_eq (t : ℝ) (d : Diagram × Diagram) :
    majorantSU t d = Real.exp (-(t / 4 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  rw [majorantSU, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem limitSU_eq (t : ℝ) (d : Diagram × Diagram) :
    limitSU t d = Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  rw [limitSU, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-! ## The hypotheses of the expansion -/

theorem abs_pair_content_le (d : Diagram × Diagram) :
    |((content d.1 + content d.2 : ℤ) : ℝ)| ≤ ((size d.1 + size d.2 : ℕ) : ℝ) ^ 2 := by
  have h1 := abs_content_le d.1
  have h2 := abs_content_le d.2
  have h3 := abs_add_le (content d.1) (content d.2)
  have h5 : (0 : ℤ) ≤ (size d.1 : ℤ) * size d.2 := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h6 : |content d.1 + content d.2| ≤ ((size d.1 + size d.2 : ℕ) : ℤ) ^ 2 := by
    push_cast
    linarith
  exact_mod_cast h6

theorem abs_pair_size_le (d : Diagram × Diagram) :
    |(size d.1 : ℝ) - size d.2| ≤ ((size d.1 + size d.2 : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) ≤ size d.1 := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ size d.2 := Nat.cast_nonneg _
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem summable_pair_weight {t : ℝ} (ht : 0 < t) :
    Summable fun d : Diagram × Diagram =>
      Real.exp (-(t / 8 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  refine (majorantSU_summable (half_pos ht)).congr fun d => ?_
  rw [majorantSU_eq]
  congr 1
  ring

theorem summandSU_abs_le {t : ℝ} (ht : 0 < t) (N : ℕ) (hN : 1 ≤ N) (d : Diagram × Diagram) :
    |summandSU N t d| ≤ Real.exp (-(t / 4 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  rw [← majorantSU_eq, ← Real.norm_eq_abs]
  exact summandSU_le hN ht d

theorem summandSU_exact' {t : ℝ} (N : ℕ) (hN : 1 ≤ N) (d : Diagram × Diagram)
    (h8 : 8 * (size d.1 + size d.2) ≤ N) :
    summandSU N t d = Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
      Real.exp (-(t * ((content d.1 + content d.2 : ℤ) : ℝ)) / N +
        t / 2 * ((size d.1 : ℝ) - size d.2) ^ 2 / N ^ 2) :=
  summandSU_exact hN t h8

/-- The coefficient of `1/N` vanishes: transposing both diagrams reverses the sign of the contents
and keeps the sizes. -/
theorem content_sum_zero (t : ℝ) :
    ∑' d : Diagram × Diagram, ((content d.1 + content d.2 : ℤ) : ℝ) *
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) = 0 := by
  refine tsum_eq_zero_of_transpose fun d => ?_
  show ((content (transpose d.1) + content (transpose d.2) : ℤ) : ℝ) *
      Real.exp (-(t / 2 * ((size (transpose d.1) + size (transpose d.2) : ℕ) : ℝ))) =
    -(((content d.1 + content d.2 : ℤ) : ℝ) *
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))))
  rw [content_transpose, content_transpose, size_transpose, size_transpose]
  push_cast
  ring

theorem limit_tsum_eq {t : ℝ} (ht : 0 < t) :
    ∑' d : Diagram × Diagram, Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) =
      (ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by
  rw [← limitSU_tsum ht]
  exact tsum_congr fun d => (limitSU_eq t d).symm

/-! ## No `1/N` term -/

/-- **No `1/N` term.** For `t > 0`, `N (torusZSU N t - φ(t/2)⁻²) → 0`: the SU(N) partition function
on a torus has no correction of order `1/N`. -/
theorem torusZSU_first_order {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) * (torusZSU N t - (ThermalCircle.euler (t / 2))⁻¹ ^ 2)) atTop
      (𝓝 0) := by
  have h := tendsto_first_correction (S := fun N d => summandSU N t d)
    (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
    (summable_pair_weight ht) (summandSU_abs_le ht) summandSU_exact'
  rw [content_sum_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [torusZSU_eq hN t, limit_tsum_eq ht]

/-! ## The `1/N²` term -/

/-- The coefficient of `1/N²` in the expansion of Migdal's SU(N) torus partition function:
`∑_{λ,μ} q^{|λ|+|μ|} (t² (c(λ)+c(μ))²/2 + t (|λ|-|μ|)²/2)` with `q = e^{-t/2}`, where `c` is the
content. -/
def torusCorrection (t : ℝ) : ℝ :=
  ∑' d : Diagram × Diagram, Real.exp (-(t / 2)) ^ (size d.1 + size d.2) *
    (t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
      t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2)

theorem torusCorrection_eq (t : ℝ) :
    torusCorrection t = ∑' d : Diagram × Diagram,
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        (t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
          t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) := by
  refine tsum_congr fun d => ?_
  rw [← Real.exp_natCast_mul, show ((size d.1 + size d.2 : ℕ) : ℝ) * -(t / 2) =
    -(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ)) by ring]

/-- **The `1/N²` term.** For `t > 0`, `N² (torusZSU N t - φ(t/2)⁻²) → torusCorrection t`. -/
theorem torusZSU_second_order {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (torusZSU N t - (ThermalCircle.euler (t / 2))⁻¹ ^ 2))
      atTop (𝓝 (torusCorrection t)) := by
  have h := tendsto_second_correction (S := fun N d => summandSU N t d)
    (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
    (summable_pair_weight ht) (summandSU_abs_le ht) summandSU_exact' (content_sum_zero t)
  rw [torusCorrection_eq]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [torusZSU_eq hN t, limit_tsum_eq ht]

/-- The coefficient of `1/N²` is positive. -/
theorem torusCorrection_pos {t : ℝ} (ht : 0 < t) : 0 < torusCorrection t := by
  have hs := summable_second (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht (summable_pair_weight ht) abs_pair_content_le
    abs_pair_size_le
  rw [torusCorrection_eq]
  refine hs.tsum_pos (fun d => ?_) ((Finsupp.single 0 1 : Diagram), (0 : Diagram)) ?_
  · have h1 : 0 ≤ t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 := by positivity
    have h2 : 0 ≤ t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2 :=
      div_nonneg (mul_nonneg ht.le (sq_nonneg _)) two_pos.le
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)
  · have hd0 : size (Finsupp.single 0 1 : Diagram) = 1 := (size_single 0 1).trans (by norm_num)
    show 0 < Real.exp (-(t / 2 * ((size (Finsupp.single 0 1 : Diagram) + size (0 : Diagram) : ℕ)
        : ℝ))) * (t ^ 2 * ((content (Finsupp.single 0 1) + content 0 : ℤ) : ℝ) ^ 2 / 2 +
          t * ((size (Finsupp.single 0 1 : Diagram) : ℝ) - size (0 : Diagram)) ^ 2 / 2)
    rw [hd0, size_zero]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 : 0 ≤ t ^ 2 * ((content (Finsupp.single 0 1) + content 0 : ℤ) : ℝ) ^ 2 / 2 := by
      positivity
    have h2 : t * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 / 2 = t / 2 := by norm_num
    linarith

end
end Theory.EuclideanWord.Strings
