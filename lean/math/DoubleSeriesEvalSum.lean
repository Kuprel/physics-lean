import math.AdSSeriesAlgebra

/-!
# Sums of convergent double power series: summability, closure, special values

`DoubleSeries.Converges U τ r` says that the terms `|uₘₙ| τ'ᵐ r'ⁿ` of the formal series
`U = ∑ uₘₙ tᵐ yⁿ` are bounded for all radii `0 ≤ τ' < τ` and `0 ≤ r' < r`. This file proves the
first consequences, for real `t` and `y`.

* `summable_weighted`: for such radii the family `mʲ nᵏ |uₘₙ| τ'ᵐ r'ⁿ` is summable, for all
  natural `j` and `k` (comparison with a product of two series `∑ mʲ qᵐ`, `q < 1`).
  `bounded_weighted` is the resulting bound on the terms.
* `summable_term`, `summable_abs_term`: at a point with `|t| < τ`, `|y| < r` the terms of the
  series and their absolute values are summable.
* `conv_const`, `conv_Y`, `conv_add`, `conv_dt`, `conv_dy`: constants and `y` converge on every
  box, and convergence on a box is closed under sums and the two formal derivatives.
* `eval_const`, `eval_Y`, `eval_add`: the sum of a constant, of `y`, and of a sum.
* `eval_axis`, `eval_initial`: on `y = 0` and on `t = 0` the double sum is a single sum.
* `abs_eval_le`: a geometric bound `|uₘₙ| ≤ C aᵐ bⁿ` on the coefficients gives
  `|eval U (t, y)| ≤ C / ((1 - a |t|) (1 - b |y|))` when `a |t| < 1` and `b |y| < 1`.

Products are in `DoubleSeriesEvalMul`, derivatives in `DoubleSeriesEvalDeriv`. Nothing is said
about points on the boundary of the box.
-/
namespace Theory.DoubleSeriesEval
noncomputable section
set_option autoImplicit false
open Theory.DoubleSeries

/-- The term of index `p = (m, n)` of the series at the point `z = (t, y)`: `uₘₙ tᵐ yⁿ`. -/
def term (U : Formal) (p : ℕ × ℕ) (z : ℝ × ℝ) : ℝ :=
  coeff₂ U p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2

/-- The sum of the series is the sum of its terms. -/
theorem eval_eq_tsum (U : Formal) (z : ℝ × ℝ) : eval U z = ∑' p : ℕ × ℕ, term U p z := rfl

/-! ## Summability inside the box -/

/-- Inside the box of convergence the terms stay summable after multiplication by powers of the
two indices. -/
theorem summable_weighted {U : Formal} {τ r τ' r' : ℝ} (h : Converges U τ r)
    (h0 : 0 ≤ τ') (h1 : τ' < τ) (h2 : 0 ≤ r') (h3 : r' < r) (j k : ℕ) :
    Summable fun p : ℕ × ℕ =>
      (p.1 : ℝ) ^ j * (p.2 : ℝ) ^ k * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2) := by
  obtain ⟨τ'', hτ1, hτ2⟩ := exists_between h1
  obtain ⟨r'', hr1, hr2⟩ := exists_between h3
  have hτpos : 0 < τ'' := lt_of_le_of_lt h0 hτ1
  have hrpos : 0 < r'' := lt_of_le_of_lt h2 hr1
  obtain ⟨C, hC⟩ := h τ'' r'' hτpos.le hτ2 hrpos.le hr2
  have hq1 : 0 ≤ τ' / τ'' := div_nonneg h0 hτpos.le
  have hq1' : τ' / τ'' < 1 := (div_lt_one hτpos).mpr hτ1
  have hq2 : 0 ≤ r' / r'' := div_nonneg h2 hrpos.le
  have hq2' : r' / r'' < 1 := (div_lt_one hrpos).mpr hr1
  have hg1 : Summable fun m : ℕ => (m : ℝ) ^ j * (τ' / τ'') ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one j
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hq1])
  have hg2 : Summable fun n : ℕ => (n : ℝ) ^ k * (r' / r'') ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hq2])
  have hgeom : Summable fun p : ℕ × ℕ =>
      ((p.1 : ℝ) ^ j * (τ' / τ'') ^ p.1) * ((p.2 : ℝ) ^ k * (r' / r'') ^ p.2) :=
    Summable.mul_of_nonneg hg1 hg2
      (fun m => mul_nonneg (pow_nonneg (Nat.cast_nonneg m) j) (pow_nonneg hq1 m))
      (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg hq2 n))
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hgeom.mul_left C)
  · exact mul_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg h0 _)) (pow_nonneg h2 _))
  · have e1 : τ' ^ p.1 = (τ' / τ'') ^ p.1 * τ'' ^ p.1 := by
      rw [← mul_pow, div_mul_cancel₀ τ' hτpos.ne']
    have e2 : r' ^ p.2 = (r' / r'') ^ p.2 * r'' ^ p.2 := by
      rw [← mul_pow, div_mul_cancel₀ r' hrpos.ne']
    have hnn : 0 ≤ ((p.1 : ℝ) ^ j * (τ' / τ'') ^ p.1) * ((p.2 : ℝ) ^ k * (r' / r'') ^ p.2) :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hq1 _))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hq2 _))
    calc (p.1 : ℝ) ^ j * (p.2 : ℝ) ^ k * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2)
        = |coeff₂ U p.1 p.2| * τ'' ^ p.1 * r'' ^ p.2 *
            (((p.1 : ℝ) ^ j * (τ' / τ'') ^ p.1) * ((p.2 : ℝ) ^ k * (r' / r'') ^ p.2)) := by
          rw [e1, e2]
          ring
      _ ≤ C * (((p.1 : ℝ) ^ j * (τ' / τ'') ^ p.1) * ((p.2 : ℝ) ^ k * (r' / r'') ^ p.2)) :=
          mul_le_mul_of_nonneg_right (hC p.1 p.2) hnn

/-- Inside the box of convergence the weighted terms are bounded. -/
theorem bounded_weighted {U : Formal} {τ r τ' r' : ℝ} (h : Converges U τ r)
    (h0 : 0 ≤ τ') (h1 : τ' < τ) (h2 : 0 ≤ r') (h3 : r' < r) (j k : ℕ) :
    ∃ C : ℝ, ∀ m n : ℕ,
      (m : ℝ) ^ j * (n : ℝ) ^ k * (|coeff₂ U m n| * τ' ^ m * r' ^ n) ≤ C := by
  have hs := summable_weighted h h0 h1 h2 h3 j k
  refine ⟨∑' p : ℕ × ℕ,
    (p.1 : ℝ) ^ j * (p.2 : ℝ) ^ k * (|coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2), fun m n => ?_⟩
  exact hs.le_tsum (m, n) fun p _ => mul_nonneg
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
    (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg h0 _)) (pow_nonneg h2 _))

/-- Inside the box of convergence the series of absolute values is summable. -/
theorem summable_abs {U : Formal} {τ r τ' r' : ℝ} (h : Converges U τ r)
    (h0 : 0 ≤ τ') (h1 : τ' < τ) (h2 : 0 ≤ r') (h3 : r' < r) :
    Summable fun p : ℕ × ℕ => |coeff₂ U p.1 p.2| * τ' ^ p.1 * r' ^ p.2 :=
  (summable_weighted h h0 h1 h2 h3 0 0).congr fun p => by
    simp only [pow_zero, one_mul]

/-- At a point of the open box the absolute values of the terms are summable. -/
theorem summable_abs_term {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {z : ℝ × ℝ}
    (h1 : |z.1| < τ) (h2 : |z.2| < r) : Summable fun p : ℕ × ℕ => |term U p z| :=
  (summable_abs hU (abs_nonneg _) h1 (abs_nonneg _) h2).congr fun p => by
    simp only [term, abs_mul, abs_pow]

/-- At a point of the open box the terms are summable. -/
theorem summable_term {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {z : ℝ × ℝ}
    (h1 : |z.1| < τ) (h2 : |z.2| < r) : Summable fun p : ℕ × ℕ => term U p z :=
  (summable_abs_term hU h1 h2).of_abs

/-! ## Closure of convergence -/

/-- The series `y` has the single coefficient `1` at `t⁰ y¹`. -/
theorem coeff₂_Y (m n : ℕ) : coeff₂ Y m n = if m = 0 ∧ n = 1 then 1 else 0 := by
  unfold coeff₂ Y
  rw [PowerSeries.coeff_C]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, PowerSeries.coeff_X]
    by_cases hn : n = 1
    · rw [ite_eq_left hn, ite_eq_left (And.intro hm hn)]
    · rw [ite_eq_right hn, ite_eq_right fun h : m = 0 ∧ n = 1 => hn h.2]
  · rw [ite_eq_right hm, map_zero, ite_eq_right fun h : m = 0 ∧ n = 1 => hm h.1]

/-- A constant converges on every box. -/
theorem conv_const (c τ r : ℝ) : Converges (const c) τ r := by
  intro τ' r' _ _ _ _
  refine ⟨|c|, fun m n => ?_⟩
  rw [AdSSeries.coeff₂_const]
  by_cases h : m = 0 ∧ n = 0
  · rw [ite_eq_left h, h.1, h.2, pow_zero, pow_zero, mul_one, mul_one]
  · rw [ite_eq_right h, abs_zero, zero_mul, zero_mul]
    exact abs_nonneg c

/-- The series `y` converges on every box. -/
theorem conv_Y (τ r : ℝ) : Converges Y τ r := by
  intro τ' r' _ _ h2 _
  refine ⟨r', fun m n => ?_⟩
  rw [coeff₂_Y]
  by_cases h : m = 0 ∧ n = 1
  · rw [ite_eq_left h, h.1, h.2, pow_zero, pow_one, abs_one, mul_one, one_mul]
  · rw [ite_eq_right h, abs_zero, zero_mul, zero_mul]
    exact h2

/-- A sum of series that converge on a box converges on it. -/
theorem conv_add {U V : Formal} {τ r : ℝ} (hU : Converges U τ r) (hV : Converges V τ r) :
    Converges (U + V) τ r := by
  intro τ' r' h0 h1 h2 h3
  obtain ⟨C, hC⟩ := hU τ' r' h0 h1 h2 h3
  obtain ⟨D, hD⟩ := hV τ' r' h0 h1 h2 h3
  refine ⟨C + D, fun m n => ?_⟩
  rw [AdSSeries.coeff₂_add]
  have hp : 0 ≤ τ' ^ m * r' ^ n := mul_nonneg (pow_nonneg h0 m) (pow_nonneg h2 n)
  calc |coeff₂ U m n + coeff₂ V m n| * τ' ^ m * r' ^ n
      = |coeff₂ U m n + coeff₂ V m n| * (τ' ^ m * r' ^ n) := mul_assoc _ _ _
    _ ≤ (|coeff₂ U m n| + |coeff₂ V m n|) * (τ' ^ m * r' ^ n) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hp
    _ = |coeff₂ U m n| * τ' ^ m * r' ^ n + |coeff₂ V m n| * τ' ^ m * r' ^ n := by ring
    _ ≤ C + D := add_le_add (hC m n) (hD m n)

/-- The formal derivative in `t` of a series that converges on a box converges on it. -/
theorem conv_dt {U : Formal} {τ r : ℝ} (hU : Converges U τ r) : Converges (dt U) τ r := by
  intro τ' r' h0 h1 h2 h3
  obtain ⟨τ1, hτ1, hτ2⟩ := exists_between h1
  have hpos : 0 < τ1 := lt_of_le_of_lt h0 hτ1
  obtain ⟨C, hC⟩ := bounded_weighted hU hpos.le hτ2 h2 h3 1 0
  refine ⟨C / τ1, fun m n => ?_⟩
  rw [AdSSeries.coeff₂_dt, le_div_iff₀ hpos]
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hpow : τ' ^ m ≤ τ1 ^ m := pow_le_pow_left₀ h0 hτ1.le m
  have h := hC (m + 1) n
  calc |((m : ℝ) + 1) * coeff₂ U (m + 1) n| * τ' ^ m * r' ^ n * τ1
      = ((m : ℝ) + 1) * |coeff₂ U (m + 1) n| * τ' ^ m * r' ^ n * τ1 := by
        rw [abs_mul, abs_of_nonneg hm]
    _ ≤ ((m : ℝ) + 1) * |coeff₂ U (m + 1) n| * τ1 ^ m * r' ^ n * τ1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (mul_nonneg hm (abs_nonneg _)))
          (pow_nonneg h2 n)) hpos.le
    _ = ((m + 1 : ℕ) : ℝ) ^ 1 * (n : ℝ) ^ 0 *
          (|coeff₂ U (m + 1) n| * τ1 ^ (m + 1) * r' ^ n) := by
        push_cast
        ring
    _ ≤ C := h

/-- The formal derivative in `y` of a series that converges on a box converges on it. -/
theorem conv_dy {U : Formal} {τ r : ℝ} (hU : Converges U τ r) : Converges (dy U) τ r := by
  intro τ' r' h0 h1 h2 h3
  obtain ⟨r1, hr1, hr2⟩ := exists_between h3
  have hpos : 0 < r1 := lt_of_le_of_lt h2 hr1
  obtain ⟨C, hC⟩ := bounded_weighted hU h0 h1 hpos.le hr2 0 1
  refine ⟨C / r1, fun m n => ?_⟩
  rw [AdSSeries.coeff₂_dy, le_div_iff₀ hpos]
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hpow : r' ^ n ≤ r1 ^ n := pow_le_pow_left₀ h2 hr1.le n
  have h := hC m (n + 1)
  calc |coeff₂ U m (n + 1) * ((n : ℝ) + 1)| * τ' ^ m * r' ^ n * r1
      = |coeff₂ U m (n + 1)| * ((n : ℝ) + 1) * τ' ^ m * r' ^ n * r1 := by
        rw [abs_mul, abs_of_nonneg hn]
    _ ≤ |coeff₂ U m (n + 1)| * ((n : ℝ) + 1) * τ' ^ m * r1 ^ n * r1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (abs_nonneg _) hn) (pow_nonneg h0 m))) hpos.le
    _ = (m : ℝ) ^ 0 * ((n + 1 : ℕ) : ℝ) ^ 1 *
          (|coeff₂ U m (n + 1)| * τ' ^ m * r1 ^ (n + 1)) := by
        push_cast
        ring
    _ ≤ C := h

/-! ## Special values -/

/-- The sum of a constant is the constant, at every point. -/
theorem eval_const (c : ℝ) (z : ℝ × ℝ) : eval (const c) z = c := by
  have h : ∀ p : ℕ × ℕ, p ≠ (0, 0) → term (const c) p z = 0 := by
    intro p hp
    have hne : ¬(p.1 = 0 ∧ p.2 = 0) := fun h => hp (Prod.ext h.1 h.2)
    unfold term
    rw [AdSSeries.coeff₂_const, ite_eq_right hne, zero_mul, zero_mul]
  rw [eval_eq_tsum, tsum_eq_single ((0, 0) : ℕ × ℕ) h]
  unfold term
  rw [AdSSeries.coeff₂_const, ite_eq_left ⟨rfl, rfl⟩, pow_zero, pow_zero, mul_one, mul_one]

/-- The sum of the series `y` is `y`, at every point. -/
theorem eval_Y (z : ℝ × ℝ) : eval Y z = z.2 := by
  have h : ∀ p : ℕ × ℕ, p ≠ (0, 1) → term Y p z = 0 := by
    intro p hp
    have hne : ¬(p.1 = 0 ∧ p.2 = 1) := fun h => hp (Prod.ext h.1 h.2)
    unfold term
    rw [coeff₂_Y, ite_eq_right hne, zero_mul, zero_mul]
  rw [eval_eq_tsum, tsum_eq_single ((0, 1) : ℕ × ℕ) h]
  unfold term
  rw [coeff₂_Y, ite_eq_left ⟨rfl, rfl⟩, pow_zero, pow_one, mul_one, one_mul]

/-- The sum is additive at the points of a box where both series converge. -/
theorem eval_add {U V : Formal} {τ r : ℝ} (hU : Converges U τ r) (hV : Converges V τ r)
    {z : ℝ × ℝ} (h1 : |z.1| < τ) (h2 : |z.2| < r) :
    eval (U + V) z = eval U z + eval V z := by
  have h := (summable_term hU h1 h2).tsum_add (summable_term hV h1 h2)
  rw [eval_eq_tsum U, eval_eq_tsum V, eval_eq_tsum (U + V), ← h]
  refine tsum_congr fun p => ?_
  unfold term
  rw [AdSSeries.coeff₂_add]
  ring

/-- On the axis `y = 0` only the terms without `y` contribute. No convergence is needed. -/
theorem eval_axis (U : Formal) (t : ℝ) :
    eval U (t, 0) = ∑' m : ℕ, coeff₂ U m 0 * t ^ m := by
  have hinj : Function.Injective fun m : ℕ => ((m, 0) : ℕ × ℕ) := fun a b h =>
    (Prod.ext_iff.mp h).1
  have hsupp : Function.support (fun p : ℕ × ℕ => term U p (t, 0)) ⊆
      Set.range fun m : ℕ => ((m, 0) : ℕ × ℕ) := by
    intro p hp
    have h2 : p.2 = 0 := by
      by_contra hne
      refine Function.mem_support.mp hp ?_
      show coeff₂ U p.1 p.2 * t ^ p.1 * (0 : ℝ) ^ p.2 = 0
      rw [zero_pow hne, mul_zero]
    exact ⟨p.1, Prod.ext rfl h2.symm⟩
  refine (hinj.tsum_eq hsupp).symm.trans (tsum_congr fun m => ?_)
  show coeff₂ U m 0 * t ^ m * (0 : ℝ) ^ 0 = coeff₂ U m 0 * t ^ m
  rw [pow_zero, mul_one]

/-- On the slice `t = 0` only the terms without `t` contribute. No convergence is needed. -/
theorem eval_initial (U : Formal) (y : ℝ) :
    eval U (0, y) = ∑' n : ℕ, coeff₂ U 0 n * y ^ n := by
  have hinj : Function.Injective fun n : ℕ => ((0, n) : ℕ × ℕ) := fun a b h =>
    (Prod.ext_iff.mp h).2
  have hsupp : Function.support (fun p : ℕ × ℕ => term U p (0, y)) ⊆
      Set.range fun n : ℕ => ((0, n) : ℕ × ℕ) := by
    intro p hp
    have h1 : p.1 = 0 := by
      by_contra hne
      refine Function.mem_support.mp hp ?_
      show coeff₂ U p.1 p.2 * (0 : ℝ) ^ p.1 * y ^ p.2 = 0
      rw [zero_pow hne, mul_zero, zero_mul]
    exact ⟨p.2, Prod.ext h1.symm rfl⟩
  refine (hinj.tsum_eq hsupp).symm.trans (tsum_congr fun n => ?_)
  show coeff₂ U 0 n * (0 : ℝ) ^ 0 * y ^ n = coeff₂ U 0 n * y ^ n
  rw [pow_zero, mul_one]

/-! ## Geometric bounds -/

/-- A geometric bound on the coefficients bounds the sum of the series by the product of two
geometric series. -/
theorem abs_eval_le {U : Formal} {C a b t y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : ∀ m n : ℕ, |coeff₂ U m n| ≤ C * a ^ m * b ^ n) (ht : a * |t| < 1)
    (hy : b * |y| < 1) : |eval U (t, y)| ≤ C / ((1 - a * |t|) * (1 - b * |y|)) := by
  have h1 : 0 ≤ a * |t| := mul_nonneg ha (abs_nonneg t)
  have h2 : 0 ≤ b * |y| := mul_nonneg hb (abs_nonneg y)
  have hg1 := hasSum_geometric_of_lt_one h1 ht
  have hg2 := hasSum_geometric_of_lt_one h2 hy
  have hprod : HasSum (fun p : ℕ × ℕ => (a * |t|) ^ p.1 * (b * |y|) ^ p.2)
      ((1 - a * |t|)⁻¹ * (1 - b * |y|)⁻¹) :=
    hg1.mul hg2 (Summable.mul_of_nonneg hg1.summable hg2.summable
      (fun m => pow_nonneg h1 m) (fun n => pow_nonneg h2 n))
  have hmaj : HasSum (fun p : ℕ × ℕ => C * ((a * |t|) ^ p.1 * (b * |y|) ^ p.2))
      (C * ((1 - a * |t|)⁻¹ * (1 - b * |y|)⁻¹)) := hprod.mul_left C
  have hbound : ∀ p : ℕ × ℕ, ‖term U p (t, y)‖ ≤
      C * ((a * |t|) ^ p.1 * (b * |y|) ^ p.2) := by
    intro p
    rw [Real.norm_eq_abs]
    show |coeff₂ U p.1 p.2 * t ^ p.1 * y ^ p.2| ≤ C * ((a * |t|) ^ p.1 * (b * |y|) ^ p.2)
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    calc |coeff₂ U p.1 p.2| * |t| ^ p.1 * |y| ^ p.2
        ≤ C * a ^ p.1 * b ^ p.2 * |t| ^ p.1 * |y| ^ p.2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hU p.1 p.2) (pow_nonneg (abs_nonneg t) _))
            (pow_nonneg (abs_nonneg y) _)
      _ = C * ((a * |t|) ^ p.1 * (b * |y|) ^ p.2) := by
          rw [mul_pow, mul_pow]
          ring
  have h : ‖eval U (t, y)‖ ≤ C * ((1 - a * |t|)⁻¹ * (1 - b * |y|)⁻¹) :=
    tsum_of_norm_bounded hmaj hbound
  rw [Real.norm_eq_abs] at h
  rw [div_eq_mul_inv, mul_inv]
  exact h

end
end Theory.DoubleSeriesEval
