import math.MinimalThetaSlope

/-!
# Minimal theta functions IV: the line `x = 1/2`

Write `G(y) = Θ(1/2 + iy) = thetaXY (1/2) y` and `y₀ = √3/2`, so that `1/2 + i y₀` is the
hexagonal point. This file proves

  `G(y₀) < G(y)` for every `y ≥ 1/2` with `y ≠ y₀`   (`thetaXY_corner_lt_line`),

and then, with `MinimalThetaSlope`, Montgomery's theorem at `α = 1` (H. L. Montgomery,
*Minimal theta functions*, Glasgow Math. J. 30 (1988) 75–85) on the chamber
`Im τ > 0`, `0 ≤ Re τ ≤ 1/2`, `|τ| ≥ 1`:

  `Θ(1/2 + i√3/2) < Θ(τ)` for every other `τ` in the chamber   (`theta_hex_lt`).

The argument on the line uses no derivatives:

* **Orbit step.** The modular map `τ ↦ -1/(τ - 1)` sends `1/2 + iy` to `x_y + i h(y)` with
  `h(y) = y/(1/4 + y²)` and `x_y = (1/2)/(1/4 + y²)`, so `G(y) = Θ(x_y + i h(y))`
  (`thetaXY_orbit`). For `1/2 ≤ y ≤ 9/5` one has `1/2 ≤ h(y) ≤ 9/5` and `x_y ∈ (0, 1]`, with
  `x_y = 1/2` only at `y = y₀`. The comparison of `MinimalThetaSlope` at height `h(y)` gives
  `G(h(y)) < G(y)` for `y ≠ y₀` (`step_lt`).
* **Contraction.** `(h(y) - y₀)(1/4 + y²) = (y - y₀)(1/4 - y₀ y)`, so `h(y) ≠ y₀` for `y ≠ y₀` and
  `|h(y) - y₀| ≤ |y - y₀|/2` for `y ≥ 1/2` (`hmap_ne`, `hmap_dist`). The iterates `hᵏ(y)` stay in
  `[1/2, 9/5] \ {y₀}`, tend to `y₀`, and `G(hᵏ(y))` decreases strictly.
* **Continuity.** `G` is continuous at `y₀` (from the Poisson form, by uniform convergence on
  `y > 1/2`), so `G(y₀) = lim G(hᵏ(y)) ≤ G(h(y)) < G(y)` (`chain`).
* **Large heights.** For `y ≥ 9/5`, `G(y) ≥ √y ≥ √(9/5)`, while
  `G(y₀) ≤ √y₀ (∑ₙ e^{-π y₀ n²})² ≤ √y₀ (13/11)² < √(9/5)` (`corner_lt_large`).
* **The chamber.** A point of the chamber other than `1/2 + i y₀` has `y > y₀`, so
  `G(y₀) < G(y) ≤ Θ(x + iy)` by the line result and `MinimalThetaSlope`.

On the line the result covers every height `y ≥ 1/2`; nothing is claimed for `y < 1/2`. Off the
line, the only statement is the chamber theorem `theta_hex_lt`. The derivative-free argument on the
line is the route taken here; it is not claimed to be Montgomery's own argument.
-/

namespace Theory.MinimalTheta
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

/-! ## Facts about `√3` -/

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem one_lt_sqrt3 : 1 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem sqrt3_lt : √3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem lt_sqrt3 : 173 / 100 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ## The orbit map -/

/-- The height of the modular image of `1/2 + iy` under `τ ↦ -1/(τ - 1)`: `h(y) = y/(1/4 + y²)`. -/
def hmap (y : ℝ) : ℝ := y / (1 / 4 + y ^ 2)

theorem hmap_mem {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 9 / 5) :
    1 / 2 ≤ hmap y ∧ hmap y ≤ 9 / 5 := by
  have hD : 0 < 1 / 4 + y ^ 2 := by positivity
  constructor
  · rw [hmap, le_div_iff₀ hD]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2)]
  · rw [hmap, div_le_iff₀ hD]
    nlinarith [sq_nonneg (y - 1 / 2)]

theorem hmap_sub_mul (y : ℝ) :
    (hmap y - √3 / 2) * (1 / 4 + y ^ 2) = (y - √3 / 2) * (1 / 4 - √3 / 2 * y) := by
  have hD : (1 / 4 + y ^ 2) ≠ 0 := by positivity
  rw [hmap, sub_mul, div_mul_cancel₀ _ hD]
  linear_combination (-y / 4) * sqrt3_sq

theorem factor_neg {y : ℝ} (hy1 : 1 / 2 ≤ y) : 1 / 4 - √3 / 2 * y < 0 := by
  nlinarith [one_lt_sqrt3]

theorem hmap_ne {y : ℝ} (hy1 : 1 / 2 ≤ y) (hne : y ≠ √3 / 2) : hmap y ≠ √3 / 2 := by
  intro h
  have key := hmap_sub_mul y
  rw [h, sub_self, zero_mul] at key
  rcases mul_eq_zero.mp key.symm with h1 | h1
  · exact hne (by linarith)
  · linarith [factor_neg hy1]

theorem hmap_dist {y : ℝ} (hy1 : 1 / 2 ≤ y) : |hmap y - √3 / 2| ≤ |y - √3 / 2| / 2 := by
  have hD : 0 < 1 / 4 + y ^ 2 := by positivity
  have hm1 := factor_neg hy1
  have hm2 : -((1 / 4 + y ^ 2) / 2) ≤ 1 / 4 - √3 / 2 * y := by
    nlinarith [sq_nonneg (y - √3 / 2), sqrt3_sq]
  have h1 : |hmap y - √3 / 2| * (1 / 4 + y ^ 2) = |y - √3 / 2| * -(1 / 4 - √3 / 2 * y) := by
    rw [← abs_of_pos hD, ← abs_mul, hmap_sub_mul, abs_mul, abs_of_neg hm1]
  have h2 : |y - √3 / 2| * -(1 / 4 - √3 / 2 * y) ≤ |y - √3 / 2| / 2 * (1 / 4 + y ^ 2) := by
    nlinarith [mul_nonneg (abs_nonneg (y - √3 / 2))
      (by linarith : 0 ≤ (1 / 4 + y ^ 2) / 2 + (1 / 4 - √3 / 2 * y))]
  exact le_of_mul_le_mul_right (by rw [h1]; exact h2) hD

/-- One orbit step lowers `G`: for `1/2 ≤ y ≤ 9/5`, `y ≠ √3/2`,
`Θ(1/2 + i h(y)) < Θ(1/2 + iy)`. -/
theorem step_lt {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 9 / 5) (hne : y ≠ √3 / 2) :
    thetaXY (1 / 2) (hmap y) < thetaXY (1 / 2) y := by
  have hy0 : 0 < y := by linarith
  have hD : 0 < 1 / 4 + y ^ 2 := by positivity
  rw [← thetaXY_orbit hy0]
  refine thetaXY_half_lt_of_ne (hmap_mem hy1 hy2).1 (by positivity) ?_ ?_
  · rw [div_le_one hD]
    nlinarith
  · intro h
    rw [div_eq_iff hD.ne'] at h
    have h2 : (y - √3 / 2) * (y + √3 / 2) = 0 := by linear_combination (-2) * h - (1 / 4) * sqrt3_sq
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hne (by linarith)
    · nlinarith [Real.sqrt_nonneg 3]

/-! ## The orbit and its limit -/

/-- The orbit `y, h(y), h(h(y)), …`. -/
def orbit (y : ℝ) (k : ℕ) : ℝ := hmap^[k] y

theorem orbit_zero (y : ℝ) : orbit y 0 = y := rfl

theorem orbit_succ (y : ℝ) (k : ℕ) : orbit y (k + 1) = hmap (orbit y k) :=
  Function.iterate_succ_apply' hmap k y

theorem orbit_spec {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 9 / 5) (hne : y ≠ √3 / 2) (k : ℕ) :
    (1 / 2 ≤ orbit y k ∧ orbit y k ≤ 9 / 5) ∧ orbit y k ≠ √3 / 2 ∧
      |orbit y k - √3 / 2| ≤ |y - √3 / 2| * (1 / 2) ^ k := by
  induction k with
  | zero => exact ⟨⟨hy1, hy2⟩, hne, by rw [orbit_zero, pow_zero, mul_one]⟩
  | succ k ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    rw [orbit_succ]
    refine ⟨hmap_mem h1 h2, hmap_ne h1 h3, ?_⟩
    calc |hmap (orbit y k) - √3 / 2| ≤ |orbit y k - √3 / 2| / 2 := hmap_dist h1
      _ ≤ |y - √3 / 2| * (1 / 2) ^ k / 2 := by linarith
      _ = |y - √3 / 2| * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring

theorem tendsto_orbit {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 9 / 5) (hne : y ≠ √3 / 2) :
    Tendsto (orbit y) atTop (𝓝 (√3 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun k : ℕ => |y - √3 / 2| * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul |y - √3 / 2|
    rwa [mul_zero] at this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hg
  rw [Real.norm_eq_abs]
  exact (orbit_spec hy1 hy2 hne k).2.2

/-! ## Continuity of `G` at `√3/2` -/

theorem continuousOn_dualSum (x : ℝ) : ContinuousOn (dualSum x) (Ioi (1 / 2)) := by
  show ContinuousOn (fun y => ∑' p : ℤ × ℤ, Real.exp (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
    Real.cos (2 * π * p.1 * p.2 * x)) (Ioi (1 / 2))
  refine continuousOn_tsum (fun p => by fun_prop) (summable_exp_sq (by norm_num : (0 : ℝ) < 1 / 2))
    (fun p y hy => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
  rw [Real.exp_le_exp]
  have hS : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hS) (sub_nonneg.mpr (mem_Ioi.mp hy).le)]

theorem continuousAt_line : ContinuousAt (fun y => √y * dualSum (1 / 2) y) (√3 / 2) := by
  have h12 : (1 / 2 : ℝ) < √3 / 2 := by linarith [one_lt_sqrt3]
  exact (Real.continuous_sqrt.continuousOn.mul (continuousOn_dualSum (1 / 2))).continuousAt
    (Ioi_mem_nhds h12)

/-! ## The contraction chain -/

/-- **The chain**: for `1/2 ≤ y ≤ 9/5`, `y ≠ √3/2`, `Θ(1/2 + i√3/2) < Θ(1/2 + iy)`. -/
theorem chain {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 9 / 5) (hne : y ≠ √3 / 2) :
    thetaXY (1 / 2) (√3 / 2) < thetaXY (1 / 2) y := by
  have hanti : Antitone fun k => thetaXY (1 / 2) (orbit y k) := by
    refine antitone_nat_of_succ_le fun k => ?_
    obtain ⟨⟨h1, h2⟩, h3, _⟩ := orbit_spec hy1 hy2 hne k
    rw [orbit_succ]
    exact (step_lt h1 h2 h3).le
  have hc0 : 0 < √3 / 2 := by positivity
  have hcont : Tendsto (fun k => thetaXY (1 / 2) (orbit y k)) atTop
      (𝓝 (thetaXY (1 / 2) (√3 / 2))) := by
    rw [thetaXY_eq _ hc0]
    refine (continuousAt_line.tendsto.comp (tendsto_orbit hy1 hy2 hne)).congr fun k => ?_
    have hk : 0 < orbit y k := by linarith [(orbit_spec hy1 hy2 hne k).1.1]
    show √(orbit y k) * dualSum (1 / 2) (orbit y k) = thetaXY (1 / 2) (orbit y k)
    rw [thetaXY_eq _ hk]
  have h1 : thetaXY (1 / 2) (√3 / 2) ≤ thetaXY (1 / 2) (hmap y) := hanti.le_of_tendsto hcont 1
  exact h1.trans_lt (step_lt hy1 hy2 hne)

/-! ## Large heights -/

/-- `e^{-π y (n+1)²} ≤ e^{-π y} (e^{-π y})ⁿ` for `y > 0`. -/
theorem gauss_succ_le {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.exp (-π * y * ((n : ℝ) + 1) ^ 2) ≤ Real.exp (-π * y) * Real.exp (-π * y) ^ n := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hy.le) (mul_nonneg hn hn),
    mul_nonneg (mul_nonneg Real.pi_pos.le hy.le) hn]

/-- `∑ₙ e^{-π y n²} ≤ 13/11` when `y > 0` and `e^{-π y} ≤ 1/12`. -/
theorem gaussSum_le {y : ℝ} (hy : 0 < y) (hq : Real.exp (-π * y) ≤ 1 / 12) :
    ∑' n : ℤ, Real.exp (-π * y * (n : ℝ) ^ 2) ≤ 13 / 11 := by
  have he : ∀ n : ℤ, Real.exp (-π * y * ((-n : ℤ) : ℝ) ^ 2) = Real.exp (-π * y * (n : ℝ) ^ 2) :=
    fun n => by rw [Int.cast_neg, neg_sq]
  have h0 : Real.exp (-π * y * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [tsum_int_of_even (summable_gauss hy) he, h0]
  have hq0 := Real.exp_pos (-π * y)
  have hq1 : Real.exp (-π * y) < 1 := by linarith
  have hg : Summable fun n : ℕ => Real.exp (-π * y) * Real.exp (-π * y) ^ n :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  have hb : ∀ n : ℕ, Real.exp (-π * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤
      Real.exp (-π * y) * Real.exp (-π * y) ^ n :=
    fun n => by exact_mod_cast gauss_succ_le hy n
  have hs : Summable fun n : ℕ => Real.exp (-π * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb hg
  have h := hs.tsum_le_tsum hb hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1] at h
  have h2 : Real.exp (-π * y) * (1 - Real.exp (-π * y))⁻¹ ≤ 1 / 11 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- `e^{-π √3/2} ≤ 1/12`. -/
theorem exp_neg_pi_corner_le : Real.exp (-π * (√3 / 2)) ≤ 1 / 12 := by
  have hs := lt_sqrt3
  have hx : 27 / 40 ≤ π * (√3 / 2) / 4 := by nlinarith [Real.pi_gt_d2]
  have h1 : 19 / 10 ≤ Real.exp (π * (√3 / 2) / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ π * (√3 / 2) / 4)
    nlinarith
  have h2 : Real.exp (π * (√3 / 2) / 4) ^ 4 = Real.exp (π * (√3 / 2)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h3 : 12 ≤ Real.exp (π * (√3 / 2)) := by
    rw [← h2]
    calc (12 : ℝ) ≤ (19 / 10) ^ 4 := by norm_num
      _ ≤ Real.exp (π * (√3 / 2) / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have h4 : Real.exp (-π * (√3 / 2)) * Real.exp (π * (√3 / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h5 := Real.exp_pos (-π * (√3 / 2))
  nlinarith

theorem dualSum_le_sq (x : ℝ) {y : ℝ} (hy : 0 < y) :
    dualSum x y ≤ (∑' n : ℤ, Real.exp (-π * y * (n : ℝ) ^ 2)) ^ 2 := by
  rw [sq, (summable_gauss hy).tsum_mul_tsum (summable_gauss hy) (summable_gauss_prod hy), dualSum]
  refine (summable_dual x hy).tsum_le_tsum (fun p => ?_) (summable_gauss_prod hy)
  rw [exp_split]
  exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)

theorem corner_le : thetaXY (1 / 2) (√3 / 2) ≤ √(√3 / 2) * (13 / 11) ^ 2 := by
  have hc0 : 0 < √3 / 2 := by positivity
  rw [thetaXY_eq _ hc0]
  refine mul_le_mul_of_nonneg_left ((dualSum_le_sq _ hc0).trans ?_) (Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ (tsum_nonneg fun _ => (Real.exp_pos _).le)
    (gaussSum_le hc0 exp_neg_pi_corner_le) 2

theorem corner_bound : √(√3 / 2) * (13 / 11) ^ 2 < √(9 / 5) := by
  rw [Real.lt_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    show ((13 / 11 : ℝ) ^ 2) ^ 2 = 28561 / 14641 by norm_num]
  linarith [sqrt3_lt]

/-- For `y ≥ 9/5`: `Θ(1/2 + i√3/2) < √(9/5) ≤ √y ≤ Θ(1/2 + iy)`. -/
theorem corner_lt_large {y : ℝ} (hy : 9 / 5 ≤ y) :
    thetaXY (1 / 2) (√3 / 2) < thetaXY (1 / 2) y := by
  have h2 : √(9 / 5) ≤ √y := Real.sqrt_le_sqrt hy
  have h3 := sqrt_le_thetaXY (1 / 2) (by linarith : (0 : ℝ) < y)
  linarith [corner_le, corner_bound]

/-! ## The line `x = 1/2` -/

/-- **The line `x = 1/2`**: for `y ≥ 1/2` with `y ≠ √3/2`,
`Θ(1/2 + i√3/2) < Θ(1/2 + iy)`. -/
theorem thetaXY_corner_lt_line {y : ℝ} (hy : 1 / 2 ≤ y) (hne : y ≠ √3 / 2) :
    thetaXY (1 / 2) (√3 / 2) < thetaXY (1 / 2) y := by
  rcases le_or_gt y (9 / 5) with h | h
  · exact chain hy h hne
  · exact corner_lt_large h.le

/-! ## The fundamental chamber -/

/-- **Minimality of the hexagonal point** (Montgomery's theorem at `α = 1`, on the half chamber
`0 ≤ Re τ ≤ 1/2`, `|τ| ≥ 1`): if `Im τ > 0`, `0 ≤ Re τ ≤ 1/2`, `|τ| ≥ 1` and
`τ ≠ 1/2 + i√3/2`, then `Θ(1/2 + i√3/2) < Θ(τ)`. -/
theorem theta_hex_lt {τ : ℂ} (him : 0 < τ.im) (hre0 : 0 ≤ τ.re) (hre1 : τ.re ≤ 1 / 2)
    (hnorm : 1 ≤ ‖τ‖) (hne : τ ≠ ⟨1 / 2, √3 / 2⟩) : theta ⟨1 / 2, √3 / 2⟩ < theta τ := by
  rw [theta_eq_thetaXY, theta_eq_thetaXY]
  show thetaXY (1 / 2) (√3 / 2) < thetaXY τ.re τ.im
  have hn2 : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.sq_norm τ
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg τ]
  have hs := sqrt3_sq
  have hs0 := Real.sqrt_nonneg 3
  have hy0 : √3 / 2 ≤ τ.im := by
    nlinarith [mul_nonneg hre0 (by linarith : (0 : ℝ) ≤ 1 / 2 - τ.re)]
  rcases eq_or_lt_of_le hy0 with h | h
  · exfalso
    have hy2 : τ.im ^ 2 = 3 / 4 := by
      rw [← h]
      linear_combination hs / 4
    have hx2 : 1 / 2 ≤ τ.re := by nlinarith
    exact hne (Complex.ext (by show τ.re = 1 / 2; linarith) (by show τ.im = √3 / 2; linarith))
  · have hy12 : 1 / 2 ≤ τ.im := by linarith [one_lt_sqrt3]
    have hline := thetaXY_corner_lt_line hy12 (ne_of_gt h)
    rcases eq_or_lt_of_le hre1 with hx1 | hx1
    · rw [hx1]
      exact hline
    · exact hline.trans (thetaXY_half_lt hy12 hre0 hx1)

end
end Theory.MinimalTheta
