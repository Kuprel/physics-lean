import math.MinimalThetaModular
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Minimal theta functions III: at a fixed height, `x = 1/2` gives the smallest value

For `y ≥ 1/2` and `0 ≤ x < 1/2` this file proves

  `Θ(1/2 + iy) < Θ(x + iy)`   (`thetaXY_half_lt`),

and, using `Θ((1 - x) + iy) = Θ(x + iy)`, the same strict inequality for every `x ∈ [0, 1]` other
than `1/2` (`thetaXY_half_lt_of_ne`). This step reduces Montgomery's theorem at `α = 1`
(H. L. Montgomery, *Minimal theta functions*, Glasgow Math. J. 30 (1988) 75–85) to the line
`x = 1/2`. The proof below is a termwise comparison of the Poisson-dual series.

The proof works with the dual series `dualSum x y = ∑ exp(-π y (n² + k²)) cos(2π n k x)` of
`MinimalThetaSeries`. With `D = 1 + cos(2πx) > 0` and `N = nk`, the elementary bound
`cos(2πNx) - cos(πN) ≥ -N² D` (`cos_diff_lower`) shows that

  `dualSum x y - dualSum (1/2) y + D (∑_n n² e^{-π y n²})²`

is a sum of nonnegative terms `slopeTerm x y (n, k)` (`tsum_slopeTerm`, `slopeTerm_nonneg`). The
four terms with `n, k = ±1` alone contribute `8 D e^{-2π y}`, while
`∑_n n² e^{-π y n²} ≤ (32/15) e^{-π y}` once `e^{-π y} ≤ 1/4`, which holds for `y ≥ 1/2`. Since
`(32/15)² < 8`, the difference `dualSum x y - dualSum (1/2) y` is positive.

The hypothesis `y ≥ 1/2` is used only through `y > 0` and `e^{-π y} ≤ 1/4`. Nothing is claimed for
`y < 1/2`. The result compares values only: it does not say that `Θ(x + iy)` is monotone in `x`.
-/

namespace Theory.MinimalTheta
noncomputable section
set_option autoImplicit false

open Real

/-! ## Trigonometric estimates -/

theorem abs_sin_nat_mul_le (n : ℕ) (w : ℝ) : |Real.sin (n * w)| ≤ n * |Real.sin w| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * w = n * w + w := by push_cast; ring
    rw [e, Real.sin_add]
    calc |Real.sin (n * w) * Real.cos w + Real.cos (n * w) * Real.sin w|
        ≤ |Real.sin (n * w) * Real.cos w| + |Real.cos (n * w) * Real.sin w| := abs_add_le _ _
      _ = |Real.sin (n * w)| * |Real.cos w| + |Real.cos (n * w)| * |Real.sin w| := by
          rw [abs_mul, abs_mul]
      _ ≤ n * |Real.sin w| * 1 + 1 * |Real.sin w| :=
          add_le_add (mul_le_mul ih (Real.abs_cos_le_one w) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * |Real.sin w| := by push_cast; ring

theorem one_sub_cos_nat_mul_le (n : ℕ) (v : ℝ) :
    1 - Real.cos (n * v) ≤ (n : ℝ) ^ 2 * (1 - Real.cos v) := by
  have h1 : Real.cos (n * v) = 1 - 2 * Real.sin (n * (v / 2)) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  have h2 : Real.cos v = 1 - 2 * Real.sin (v / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  have h3 : Real.sin (n * (v / 2)) ^ 2 ≤ (n : ℝ) ^ 2 * Real.sin (v / 2) ^ 2 := by
    have h' : |Real.sin (n * (v / 2))| ^ 2 ≤ ((n : ℝ) * |Real.sin (v / 2)|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le n (v / 2)) 2
    rwa [sq_abs, mul_pow, sq_abs] at h'
  rw [h1, h2]
  linarith

theorem one_sub_cos_int_mul_le (N : ℤ) (v : ℝ) :
    1 - Real.cos (N * v) ≤ (N : ℝ) ^ 2 * (1 - Real.cos v) := by
  obtain ⟨n, rfl | rfl⟩ := N.eq_nat_or_neg
  · rw [Int.cast_natCast]
    exact one_sub_cos_nat_mul_le n v
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, neg_sq]
    exact one_sub_cos_nat_mul_le n v

/-- For an integer `N`: `cos(2πNx) - cos(πN) ≥ -N² (1 + cos 2πx)`. -/
theorem cos_diff_lower (N : ℤ) (x : ℝ) :
    -((N : ℝ) ^ 2 * (1 + Real.cos (2 * π * x))) ≤
      Real.cos (2 * π * N * x) - Real.cos (π * N) := by
  have e1 : Real.cos (2 * π * N * x) = Real.cos (N * π) * Real.cos (N * (π - 2 * π * x)) := by
    rw [show 2 * π * (N : ℝ) * x = N * π - N * (π - 2 * π * x) by ring, Real.cos_sub,
      Real.sin_int_mul_pi, zero_mul, add_zero]
  have e2 : 1 + Real.cos (2 * π * x) = 1 - Real.cos (π - 2 * π * x) := by
    rw [Real.cos_pi_sub]
    ring
  rw [e1, e2, mul_comm π]
  have hb := one_sub_cos_int_mul_le N (π - 2 * π * x)
  have hc := Real.cos_le_one (N * (π - 2 * π * x))
  have hd := Real.cos_le_one (N * π)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)]

theorem cos_unit {u : ℝ} (hu : u ^ 2 = 1) (t : ℝ) : Real.cos (t * u) = Real.cos t := by
  have h : (u - 1) * (u + 1) = 0 := by linear_combination hu
  rcases mul_eq_zero.mp h with h | h
  · rw [show u = 1 by linarith, mul_one]
  · rw [show u = -1 by linarith, mul_neg_one, Real.cos_neg]

/-! ## Numerical facts -/

/-- `e^{-π y} ≤ 1/4` for `y ≥ 1/2`. -/
theorem exp_neg_pi_le {y : ℝ} (hy : 1 / 2 ≤ y) : Real.exp (-π * y) ≤ 1 / 4 := by
  have hpi := Real.pi_gt_three
  have h1 : 2 ≤ Real.exp (π / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ π / 4)
    nlinarith
  have h2 : Real.exp (π / 4) ^ 2 ≤ Real.exp (π * y) := by
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    nlinarith
  have h3 : Real.exp (-π * y) * Real.exp (π * y) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 : 4 ≤ Real.exp (π * y) := by nlinarith
  have h5 := Real.exp_pos (-π * y)
  nlinarith

theorem succ_sq_le_four_pow (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (4 : ℝ) n]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem sq_gauss_succ_le {y : ℝ} (hy : 0 < y) (hq : Real.exp (-π * y) ≤ 1 / 4) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * Real.exp (-π * y * ((n : ℝ) + 1) ^ 2) ≤
      Real.exp (-π * y) * (1 / 16) ^ n := by
  have hq0 : 0 < Real.exp (-π * y) := Real.exp_pos _
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (n := 2) (by norm_num) n
  have h2 : Real.exp (-π * y * ((n : ℝ) + 1) ^ 2) ≤
      Real.exp (-π * y) * (Real.exp (-π * y) ^ 3) ^ n := by
    rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hy.le) (sub_nonneg.mpr hn)]
  have h3 : Real.exp (-π * y) ^ 3 ≤ 1 / 64 := by
    calc Real.exp (-π * y) ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hq0.le hq 3
      _ = 1 / 64 := by norm_num
  calc ((n : ℝ) + 1) ^ 2 * Real.exp (-π * y * ((n : ℝ) + 1) ^ 2)
      ≤ 4 ^ n * (Real.exp (-π * y) * (Real.exp (-π * y) ^ 3) ^ n) :=
        mul_le_mul (succ_sq_le_four_pow n) h2 (Real.exp_pos _).le (by positivity)
    _ ≤ 4 ^ n * (Real.exp (-π * y) * (1 / 64) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h3 n) hq0.le) (by positivity)
    _ = Real.exp (-π * y) * (4 * (1 / 64)) ^ n := by rw [mul_pow]; ring
    _ = Real.exp (-π * y) * (1 / 16) ^ n := by norm_num

/-- A sum over `ℤ` of an even function: `∑_n f(n) = f(0) + 2 ∑_{n ≥ 0} f(n + 1)`. -/
theorem tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (he : ∀ n, f (-n) = f n) :
    ∑' n, f n = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  have h1 : Summable fun n : ℕ => f n := hf.comp_injective Nat.cast_injective
  have h2 : ∑' n : ℕ, (f n + f (-n)) = 2 * ∑' n : ℕ, f n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [he, two_mul]
  have h3 : ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    rw [h1.tsum_eq_zero_add, Nat.cast_zero]
  have h4 := tsum_nat_add_neg hf
  linarith

/-- The second moment `A(y) = ∑_n n² exp(-π y n²)`. -/
def sqMoment (y : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-π * y * (n : ℝ) ^ 2)

theorem sqMoment_nonneg (y : ℝ) : 0 ≤ sqMoment y :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- `A(y) ≤ (32/15) e^{-π y}` when `e^{-π y} ≤ 1/4`. -/
theorem sqMoment_le {y : ℝ} (hy : 0 < y) (hq : Real.exp (-π * y) ≤ 1 / 4) :
    sqMoment y ≤ 32 / 15 * Real.exp (-π * y) := by
  have he : ∀ n : ℤ, ((-n : ℤ) : ℝ) ^ 2 * Real.exp (-π * y * ((-n : ℤ) : ℝ) ^ 2) =
      (n : ℝ) ^ 2 * Real.exp (-π * y * (n : ℝ) ^ 2) := fun n => by rw [Int.cast_neg, neg_sq]
  have h0 : ((0 : ℤ) : ℝ) ^ 2 * Real.exp (-π * y * ((0 : ℤ) : ℝ) ^ 2) = 0 := by simp
  rw [sqMoment, tsum_int_of_even (summable_sq_gauss hy) he, h0]
  have hg : Summable fun n : ℕ => Real.exp (-π * y) * (1 / 16 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb : ∀ n : ℕ, (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 *
      Real.exp (-π * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤ Real.exp (-π * y) * (1 / 16 : ℝ) ^ n :=
    fun n => by exact_mod_cast sq_gauss_succ_le hy hq n
  have hs : Summable fun n : ℕ => (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 *
      Real.exp (-π * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hb hg
  have h := hs.tsum_le_tsum hb hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - 1 / 16 : ℝ)⁻¹ = 16 / 15 by norm_num] at h
  linarith

/-! ## The termwise comparison -/

/-- The `(n, k)` term of `dualSum x y - dualSum (1/2) y`, plus the correction
`(1 + cos 2πx) n² k² exp(-π y (n² + k²))` that makes it nonnegative. -/
def slopeTerm (x y : ℝ) (p : ℤ × ℤ) : ℝ :=
  Real.exp (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
      (Real.cos (2 * π * p.1 * p.2 * x) - Real.cos (2 * π * p.1 * p.2 * (1 / 2))) +
    (1 + Real.cos (2 * π * x)) *
      (((p.1 : ℝ) ^ 2 * Real.exp (-π * y * (p.1 : ℝ) ^ 2)) *
        ((p.2 : ℝ) ^ 2 * Real.exp (-π * y * (p.2 : ℝ) ^ 2)))

theorem slopeTerm_nonneg (x y : ℝ) (p : ℤ × ℤ) : 0 ≤ slopeTerm x y p := by
  have h := cos_diff_lower (p.1 * p.2) x
  rw [show 2 * π * ((p.1 * p.2 : ℤ) : ℝ) * x = 2 * π * p.1 * p.2 * x by rw [Int.cast_mul]; ring,
    show π * ((p.1 * p.2 : ℤ) : ℝ) = 2 * π * p.1 * p.2 * (1 / 2) by rw [Int.cast_mul]; ring,
    Int.cast_mul, mul_pow] at h
  have hE := Real.exp_pos (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hW : ((p.1 : ℝ) ^ 2 * Real.exp (-π * y * (p.1 : ℝ) ^ 2)) *
      ((p.2 : ℝ) ^ 2 * Real.exp (-π * y * (p.2 : ℝ) ^ 2)) =
      (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 * Real.exp (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [exp_split]
    ring
  rw [slopeTerm, hW]
  nlinarith [mul_le_mul_of_nonneg_left h hE.le]

set_option maxHeartbeats 1000000 in
theorem summable_weight {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℤ × ℤ => ((p.1 : ℝ) ^ 2 * Real.exp (-π * y * (p.1 : ℝ) ^ 2)) *
      ((p.2 : ℝ) ^ 2 * Real.exp (-π * y * (p.2 : ℝ) ^ 2)) :=
  (summable_sq_gauss hy).mul_of_nonneg (summable_sq_gauss hy)
    (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem tsum_weight {y : ℝ} (hy : 0 < y) :
    ∑' p : ℤ × ℤ, ((p.1 : ℝ) ^ 2 * Real.exp (-π * y * (p.1 : ℝ) ^ 2)) *
      ((p.2 : ℝ) ^ 2 * Real.exp (-π * y * (p.2 : ℝ) ^ 2)) = sqMoment y * sqMoment y :=
  ((summable_sq_gauss hy).tsum_mul_tsum (summable_sq_gauss hy) (summable_weight hy)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem summable_slopeTerm (x : ℝ) {y : ℝ} (hy : 0 < y) : Summable (slopeTerm x y) := by
  refine (((summable_dual x hy).sub (summable_dual (1 / 2) hy)).add
    ((summable_weight hy).mul_left (1 + Real.cos (2 * π * x)))).congr fun p => ?_
  rw [slopeTerm]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem tsum_slopeTerm (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∑' p, slopeTerm x y p = dualSum x y - dualSum (1 / 2) y +
      (1 + Real.cos (2 * π * x)) * (sqMoment y * sqMoment y) := by
  have h1 := summable_dual x hy
  have h2 := summable_dual (1 / 2) hy
  have h3 := (summable_weight hy).mul_left (1 + Real.cos (2 * π * x))
  rw [dualSum, dualSum, ← tsum_weight hy, ← tsum_mul_left, ← h1.tsum_sub h2,
    ← (h1.sub h2).tsum_add h3]
  exact tsum_congr fun p => by rw [slopeTerm]; ring

theorem slopeTerm_unit (x y : ℝ) {p : ℤ × ℤ} (h1 : (p.1 : ℝ) ^ 2 = 1) (h2 : (p.2 : ℝ) ^ 2 = 1) :
    slopeTerm x y p = 2 * (1 + Real.cos (2 * π * x)) * Real.exp (-(2 * π * y)) := by
  have hu : ((p.1 : ℝ) * p.2) ^ 2 = 1 := by rw [mul_pow, h1, h2, one_mul]
  have c1 : Real.cos (2 * π * p.1 * p.2 * x) = Real.cos (2 * π * x) := by
    rw [show 2 * π * (p.1 : ℝ) * p.2 * x = 2 * π * x * ((p.1 : ℝ) * p.2) by ring, cos_unit hu]
  have c2 : Real.cos (2 * π * p.1 * p.2 * (1 / 2)) = -1 := by
    rw [show 2 * π * (p.1 : ℝ) * p.2 * (1 / 2) = π * ((p.1 : ℝ) * p.2) by ring, cos_unit hu,
      Real.cos_pi]
  rw [slopeTerm, h1, h2, c1, c2, one_mul, ← Real.exp_add,
    show -π * y * (1 + 1) = -(2 * π * y) by ring,
    show -π * y * 1 + -π * y * 1 = -(2 * π * y) by ring]
  ring

theorem sq_of_mem_pm {a : ℤ} (h : a ∈ ({1, -1} : Finset ℤ)) : (a : ℝ) ^ 2 = 1 := by
  rcases Finset.mem_insert.mp h with h | h
  · rw [h]
    norm_num
  · rw [Finset.mem_singleton.mp h]
    norm_num

theorem sum_slopeTerm_unit (x y : ℝ) :
    ∑ p ∈ ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ), slopeTerm x y p =
      8 * (1 + Real.cos (2 * π * x)) * Real.exp (-(2 * π * y)) := by
  have h : ∀ p ∈ ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ),
      slopeTerm x y p = 2 * (1 + Real.cos (2 * π * x)) * Real.exp (-(2 * π * y)) :=
    fun p hp => slopeTerm_unit x y (sq_of_mem_pm (Finset.mem_product.mp hp).1)
      (sq_of_mem_pm (Finset.mem_product.mp hp).2)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_product,
    Finset.card_pair (by norm_num), nsmul_eq_mul]
  push_cast
  ring

/-! ## The comparison -/

/-- **The line `x = 1/2` gives the smaller value, dual form**: for `y ≥ 1/2` and `0 ≤ x < 1/2`,
`dualSum (1/2) y < dualSum x y`. -/
theorem dualSum_lt {x y : ℝ} (hy : 1 / 2 ≤ y) (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    dualSum (1 / 2) y < dualSum x y := by
  have hy0 : 0 < y := by linarith
  have hD : 0 < 1 + Real.cos (2 * π * x) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * π * x) le_rfl
      (by nlinarith [Real.pi_pos] : 2 * π * x < π)
    rw [Real.cos_pi] at h
    linarith
  have hq := exp_neg_pi_le hy
  have hq0 := Real.exp_pos (-π * y)
  have hA := sqMoment_le hy0 hq
  have hS := (summable_slopeTerm x hy0).sum_le_tsum
    (({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ)) (fun p _ => slopeTerm_nonneg x y p)
  have hexp : Real.exp (-(2 * π * y)) = Real.exp (-π * y) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [sum_slopeTerm_unit, tsum_slopeTerm x hy0, hexp] at hS
  have hAA : sqMoment y * sqMoment y ≤ (32 / 15 * Real.exp (-π * y)) ^ 2 := by
    rw [sq]
    exact mul_le_mul hA hA (sqMoment_nonneg y) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hAA hD.le, mul_pos hD (pow_pos hq0 2)]

/-- **The line `x = 1/2` gives the smaller value**: for `y ≥ 1/2` and `0 ≤ x < 1/2`,
`Θ(1/2 + iy) < Θ(x + iy)`. -/
theorem thetaXY_half_lt {x y : ℝ} (hy : 1 / 2 ≤ y) (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    thetaXY (1 / 2) y < thetaXY x y := by
  have hy0 : 0 < y := by linarith
  rw [thetaXY_eq _ hy0, thetaXY_eq _ hy0]
  exact mul_lt_mul_of_pos_left (dualSum_lt hy hx0 hx1) (Real.sqrt_pos.mpr hy0)

/-- For `y ≥ 1/2` and `x ∈ [0, 1]`, `x ≠ 1/2`: `Θ(1/2 + iy) < Θ(x + iy)`. -/
theorem thetaXY_half_lt_of_ne {x y : ℝ} (hy : 1 / 2 ≤ y) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : x ≠ 1 / 2) : thetaXY (1 / 2) y < thetaXY x y := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact thetaXY_half_lt hy hx0 h
  · rw [← thetaXY_one_sub x y]
    exact thetaXY_half_lt hy (by linarith) (by linarith)

end
end Theory.MinimalTheta
