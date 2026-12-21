import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Expanding a sum of perturbed Boltzmann weights in `1/N`

This file is the analytic half of the `1/N` expansion of SU(N) Yang–Mills theory on a torus. It
knows nothing about Young diagrams. It considers weights `S_N(d)` indexed by an arbitrary type,
with a size `n(d) ∈ ℕ` and two real numbers `C(d)`, `D(d)` such that `|C(d)| ≤ n(d)²` and
`|D(d)| ≤ n(d)`, and it assumes:

* a uniform bound `|S_N(d)| ≤ e^{-t n(d)/4}` for `N ≥ 1`;
* the exact form `S_N(d) = e^{-t n(d)/2} · e^{-t C(d)/N + t D(d)²/(2N²)}` whenever `8 n(d) ≤ N`;
* summability of `e^{-t n(d)/8}`.

With `L(d) = e^{-t n(d)/2}` it proves, for `t > 0`,

* `N (∑ S_N - ∑ L) → -t ∑ C L` (`tendsto_first_correction`), and
* if `∑ C L = 0`, then `N² (∑ S_N - ∑ L) → ∑ L (t² C²/2 + t D²/2)` (`tendsto_second_correction`).

The proof is dominated convergence for sums (Tannery's theorem). For `8 n ≤ N` the exponent
`x = -tC/N + tD²/(2N²)` obeys `|x| ≤ 3tn/16` and `N|x| ≤ 3tn²/2`, and the bounds
`|eˣ - 1| ≤ |x| e^{|x|}` and `|eˣ - 1 - x| ≤ 2x² e^{|x|}` give the majorant `K n⁴ e^{-tn/4}`.
For `8 n > N` the uniform bound gives the same majorant, since then `N < 8n`. The term-by-term
limits are Taylor's theorem for `eˣ` at second and third order.

Nothing here is specific to gauge theory: `EuclideanWordTorusCorrection` checks the hypotheses for
Migdal's SU(N) sum over pairs of Young diagrams. Terms beyond the second order are not treated.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Nat

/-! ## Bounds on the exponential function -/

/-- `|eˣ - 1| ≤ |x| e^{|x|}` for every real `x`. -/
theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h2 : (1 - x) * Real.exp x ≤ 1 := by
      have h3 := Real.add_one_le_exp (-x)
      have h4 : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
        _ = 1 := h4
    rw [abs_of_nonneg hx, abs_of_nonneg (show (0 : ℝ) ≤ Real.exp x - 1 by linarith)]
    linarith
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have h5 : |x| ≤ |x| * Real.exp |x| := le_mul_of_one_le_right (abs_nonneg x) h3
    have h6 : -x ≤ |x| := neg_le_abs x
    rw [abs_of_nonpos (show Real.exp x - 1 ≤ 0 by linarith)]
    linarith

/-- `|eˣ - 1 - x| ≤ 2 x² e^{|x|}` for every real `x`. -/
theorem abs_exp_sub_one_sub_le (x : ℝ) : |Real.exp x - 1 - x| ≤ 2 * x ^ 2 * Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h0 : x ^ 2 ≤ x ^ 2 * Real.exp |x| := le_mul_of_one_le_right hx2 he
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Real.abs_exp_sub_one_sub_id_le hx
    linarith
  · have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : |x| + 1 ≤ Real.exp |x| := Real.add_one_le_exp |x|
    have h3 : 1 ≤ x ^ 2 := by
      have h := one_le_pow₀ (n := 2) hx.le
      rwa [sq_abs] at h
    have h4 : Real.exp |x| ≤ x ^ 2 * Real.exp |x| := le_mul_of_one_le_left (Real.exp_pos _).le h3
    have h5 : 0 < Real.exp x := Real.exp_pos x
    have h6 : -x ≤ |x| := neg_le_abs x
    have h7 : x ≤ |x| := le_abs_self x
    rw [abs_le]
    constructor <;> linarith

/-- `|eˣ - 1 - x - x²/2| ≤ 2 |x|³ e^{|x|}` for every real `x`. -/
theorem abs_exp_sub_quadratic_le (x : ℝ) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ 2 * |x| ^ 3 * Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hx3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  have h0 : |x| ^ 3 ≤ |x| ^ 3 * Real.exp |x| := le_mul_of_one_le_right hx3 he
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Real.exp_bound hx (show (0 : ℕ) < 3 by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith
  · have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : 1 + |x| + |x| ^ 2 / 2 ≤ Real.exp |x| :=
      Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
    have h3 : 1 ≤ |x| ^ 3 := one_le_pow₀ hx.le
    have h4 : Real.exp |x| ≤ |x| ^ 3 * Real.exp |x| :=
      le_mul_of_one_le_left (Real.exp_pos _).le h3
    have h5 : 0 < Real.exp x := Real.exp_pos x
    have h6 : -x ≤ |x| := neg_le_abs x
    have h7 : x ≤ |x| := le_abs_self x
    have h8 : |x| ^ 2 = x ^ 2 := sq_abs x
    have h9 : 0 ≤ (x + 1) ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- `xᵏ e^{-ax} ≤ k! (2/a)ᵏ e^{-ax/2}` for `a > 0` and `x ≥ 0`. -/
theorem pow_mul_exp_neg_le (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ k * Real.exp (-(a * x)) ≤ k ! * (2 / a) ^ k * Real.exp (-(a / 2 * x)) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg (div_nonneg ha.le zero_le_two) hx) k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  have e1 : x ^ k = (2 / a) ^ k * (a / 2 * x) ^ k := by
    rw [← mul_pow, ← mul_assoc, div_mul_div_comm, mul_comm 2 a,
      div_self (mul_pos ha two_pos).ne', one_mul]
  have e2 : Real.exp (-(a * x)) = Real.exp (-(a / 2 * x)) * Real.exp (-(a / 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (a / 2 * x) * Real.exp (-(a / 2 * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp : 0 ≤ (2 / a) ^ k := pow_nonneg (div_nonneg zero_le_two ha.le) k
  have hE : 0 < Real.exp (-(a / 2 * x)) := Real.exp_pos _
  calc x ^ k * Real.exp (-(a * x))
      = (2 / a) ^ k * (a / 2 * x) ^ k *
          (Real.exp (-(a / 2 * x)) * Real.exp (-(a / 2 * x))) := by rw [e1, e2]
    _ ≤ (2 / a) ^ k * (Real.exp (a / 2 * x) * k !) *
          (Real.exp (-(a / 2 * x)) * Real.exp (-(a / 2 * x))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp) (mul_nonneg hE.le hE.le)
    _ = k ! * (2 / a) ^ k * Real.exp (-(a / 2 * x)) := by
        linear_combination ((k ! : ℝ) * (2 / a) ^ k * Real.exp (-(a / 2 * x))) * e3

/-! ## Term-by-term limits -/

theorem tendsto_zero_of_mul_tendsto {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) * x N) atTop (𝓝 a)) : Tendsto x atTop (𝓝 0) := by
  have h2 := h.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_comm (N : ℝ) (x N), mul_inv_cancel_right₀ hN']

/-- If `N xₙ → a`, then `N (e^{xₙ} - 1) → a`. -/
theorem tendsto_mul_exp_sub_one {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) * x N) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (Real.exp (x N) - 1)) atTop (𝓝 a) := by
  have hx0 := tendsto_zero_of_mul_tendsto h
  have hB : Tendsto (fun N : ℕ => 2 * |(N : ℝ) * x N| * |x N| * Real.exp |x N|) atTop
      (𝓝 0) := by
    have h1 := ((h.abs.const_mul 2).mul hx0.abs).mul
      ((Real.continuous_exp.tendsto _).comp hx0.abs)
    rw [abs_zero, mul_zero, zero_mul] at h1
    exact h1
  have hR : Tendsto (fun N : ℕ => (N : ℝ) * (Real.exp (x N) - 1 - x N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hB
    rw [Real.norm_eq_abs, abs_mul]
    have e : |(N : ℝ)| * (2 * x N ^ 2 * Real.exp |x N|) =
        2 * |(N : ℝ) * x N| * |x N| * Real.exp |x N| := by
      rw [abs_mul, ← sq_abs (x N)]
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (x N)) (abs_nonneg _)
  have h2 := h.add hR
  rw [add_zero] at h2
  exact h2.congr fun N => by ring

/-- If `N xₙ → a` and `N² xₙ - N a → b`, then `N² (e^{xₙ} - 1) - N a → a²/2 + b`. -/
theorem tendsto_sq_mul_exp_sub_one {x : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) * x N) atTop (𝓝 a))
    (h' : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * x N - N * a) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (Real.exp (x N) - 1) - N * a) atTop
      (𝓝 (a ^ 2 / 2 + b)) := by
  have hx0 := tendsto_zero_of_mul_tendsto h
  have hB : Tendsto (fun N : ℕ => 2 * ((N : ℝ) * x N) ^ 2 * |x N| * Real.exp |x N|) atTop
      (𝓝 0) := by
    have h1 := (((h.pow 2).const_mul 2).mul hx0.abs).mul
      ((Real.continuous_exp.tendsto _).comp hx0.abs)
    rw [abs_zero, mul_zero, zero_mul] at h1
    exact h1
  have hR : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (Real.exp (x N) - 1 - x N - x N ^ 2 / 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hB
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
    have e : (N : ℝ) ^ 2 * (2 * |x N| ^ 3 * Real.exp |x N|) =
        2 * ((N : ℝ) * x N) ^ 2 * |x N| * Real.exp |x N| := by
      rw [mul_pow, ← sq_abs (x N)]
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_quadratic_le (x N)) (sq_nonneg _)
  have h2 := (hR.add ((h.pow 2).div_const 2)).add h'
  rw [zero_add] at h2
  exact h2.congr fun N => by ring

/-! ## The majorant -/

/-- For `8 n ≤ N` the exponent `x = -tc/N + t e²/(2N²)`, with `|c| ≤ n²` and `|e| ≤ n`, obeys
`N |x| ≤ 3tn²/2` and `|x| ≤ 3tn/16`. -/
theorem exponent_bound {t c e M nn : ℝ} (ht : 0 < t) (hc : |c| ≤ nn ^ 2) (he : |e| ≤ nn)
    (hM : 1 ≤ M) (h8 : 8 * nn ≤ M) :
    M * |-(t * c) / M + t / 2 * e ^ 2 / M ^ 2| ≤ 3 / 2 * t * nn ^ 2 ∧
      |-(t * c) / M + t / 2 * e ^ 2 / M ^ 2| ≤ 3 / 16 * t * nn := by
  have hM0 : 0 < M := by linarith
  have hnn : 0 ≤ nn := le_trans (abs_nonneg e) he
  have he2 : e ^ 2 ≤ nn ^ 2 := by
    rw [← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  obtain ⟨X, hX⟩ : ∃ X, X = -(t * c) / M + t / 2 * e ^ 2 / M ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hMinv : M * M⁻¹ = 1 := mul_inv_cancel₀ hM0.ne'
  have hMX : M * X = -(t * c) + t / 2 * e ^ 2 / M := by
    rw [hX]
    linear_combination (-(t * c) + t / 2 * e ^ 2 / M) * hMinv
  have hq : 0 ≤ t / 2 * e ^ 2 / M := div_nonneg (mul_nonneg (by linarith) (sq_nonneg e)) hM0.le
  have hq' : t / 2 * e ^ 2 / M ≤ t / 2 * nn ^ 2 := by
    rw [div_le_iff₀ hM0]
    have a1 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ t / 2 by linarith)
    have a2 := mul_le_mul_of_nonneg_left hM
      (mul_nonneg (show (0 : ℝ) ≤ t / 2 by linarith) (sq_nonneg nn))
    linarith
  have h1 : M * |X| ≤ 3 / 2 * t * nn ^ 2 := by
    have e1 : M * |X| = |-(t * c) + t / 2 * e ^ 2 / M| := by
      rw [← hMX, abs_mul, abs_of_pos hM0]
    have e2 : |-(t * c)| = t * |c| := by rw [abs_neg, abs_mul, abs_of_pos ht]
    have a1 := mul_le_mul_of_nonneg_left hc ht.le
    calc M * |X| = |-(t * c) + t / 2 * e ^ 2 / M| := e1
      _ ≤ |-(t * c)| + |t / 2 * e ^ 2 / M| := abs_add_le _ _
      _ = t * |c| + t / 2 * e ^ 2 / M := by rw [e2, abs_of_nonneg hq]
      _ ≤ 3 / 2 * t * nn ^ 2 := by linarith
  refine ⟨h1, ?_⟩
  refine le_of_mul_le_mul_left ?_ hM0
  have a1 : nn * (8 * nn) ≤ nn * M := mul_le_mul_of_nonneg_left h8 hnn
  have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 3 / 16 * t by linarith)
  linarith

theorem nat_pow_le_four (n : ℕ) :
    (n : ℝ) ≤ (n : ℝ) ^ 4 ∧ (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 ∧ (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    norm_num
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    refine ⟨?_, ?_, ?_⟩
    · calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    · exact pow_le_pow_right₀ h1 (by norm_num)
    · exact pow_le_pow_right₀ h1 (by norm_num)

/-- The majorant at first order. -/
theorem dom_first {t c e s : ℝ} {nn N : ℕ} (ht : 0 < t) (hN : 1 ≤ N)
    (hc : |c| ≤ (nn : ℝ) ^ 2) (he : |e| ≤ nn)
    (hle : |s| ≤ Real.exp (-(t / 4 * nn)))
    (heq : 8 * nn ≤ N → s = Real.exp (-(t / 2 * nn)) *
      Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) :
    |(N : ℝ) * (s - Real.exp (-(t / 2 * nn)))| ≤
      (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by
  have hn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have hM : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < N := by linarith
  have htn : 0 ≤ t * nn := mul_nonneg ht.le hn0
  have hE4 : 0 < Real.exp (-(t / 4 * nn)) := Real.exp_pos _
  have hL0 : 0 < Real.exp (-(t / 2 * nn)) := Real.exp_pos _
  have hL : Real.exp (-(t / 2 * nn)) ≤ Real.exp (-(t / 4 * nn)) :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨h14, h24, -⟩ := nat_pow_le_four nn
  have hn4 : (0 : ℝ) ≤ (nn : ℝ) ^ 4 := by positivity
  by_cases h8 : 8 * nn ≤ N
  · rw [heq h8]
    obtain ⟨hX1, hX2⟩ := exponent_bound ht hc he hM (by exact_mod_cast h8)
    obtain ⟨X, hX⟩ : ∃ X, X = -(t * c) / N + t / 2 * e ^ 2 / N ^ 2 := ⟨_, rfl⟩
    rw [← hX] at hX1 hX2 ⊢
    have h1 := abs_exp_sub_one_le_mul X
    have h2 : Real.exp |X| ≤ Real.exp (3 / 16 * t * nn) := Real.exp_le_exp.mpr hX2
    have h3 : Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) ≤
        Real.exp (-(t / 4 * nn)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have e1 : |(N : ℝ) * (Real.exp (-(t / 2 * nn)) * Real.exp X - Real.exp (-(t / 2 * nn)))| =
        Real.exp (-(t / 2 * nn)) * ((N : ℝ) * |Real.exp X - 1|) := by
      rw [show (N : ℝ) * (Real.exp (-(t / 2 * nn)) * Real.exp X - Real.exp (-(t / 2 * nn))) =
          Real.exp (-(t / 2 * nn)) * ((N : ℝ) * (Real.exp X - 1)) by ring,
        abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos hM0]
    have hq : 0 ≤ 3 / 2 * t * (nn : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hk : 3 / 2 * t * (nn : ℝ) ^ 2 ≤ (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a1 := mul_le_mul_of_nonneg_left h24 (show (0 : ℝ) ≤ 3 / 2 * t by linarith)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 128 + 13 / 2 * t + 5 * t ^ 2 by linarith [sq_nonneg t]) hn4
      linarith
    rw [e1]
    calc Real.exp (-(t / 2 * nn)) * ((N : ℝ) * |Real.exp X - 1|)
        ≤ Real.exp (-(t / 2 * nn)) * ((N : ℝ) * (|X| * Real.exp |X|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hM0.le) hL0.le
      _ = Real.exp (-(t / 2 * nn)) * Real.exp |X| * ((N : ℝ) * |X|) := by ring
      _ ≤ Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) * (3 / 2 * t * (nn : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hL0.le) hX1 (by positivity) (by positivity)
      _ ≤ Real.exp (-(t / 4 * nn)) * (3 / 2 * t * (nn : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h3 hq
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring
  · have h8' : (N : ℝ) < 8 * nn := by exact_mod_cast not_le.mp h8
    have hs : |s - Real.exp (-(t / 2 * nn))| ≤ 2 * Real.exp (-(t / 4 * nn)) := by
      calc |s - Real.exp (-(t / 2 * nn))| ≤ |s| + |Real.exp (-(t / 2 * nn))| := abs_sub _ _
        _ = |s| + Real.exp (-(t / 2 * nn)) := by rw [abs_of_pos hL0]
        _ ≤ 2 * Real.exp (-(t / 4 * nn)) := by linarith
    have hk : 16 * (nn : ℝ) ≤ (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 112 + 8 * t + 5 * t ^ 2 by linarith [sq_nonneg t]) hn4
      linarith
    rw [abs_mul, abs_of_pos hM0]
    calc (N : ℝ) * |s - Real.exp (-(t / 2 * nn))|
        ≤ (8 * nn) * (2 * Real.exp (-(t / 4 * nn))) :=
          mul_le_mul h8'.le hs (abs_nonneg _) (by positivity)
      _ = Real.exp (-(t / 4 * nn)) * (16 * nn) := by ring
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring

/-- The majorant at second order. -/
theorem dom_second {t c e s : ℝ} {nn N : ℕ} (ht : 0 < t) (hN : 1 ≤ N)
    (hc : |c| ≤ (nn : ℝ) ^ 2) (he : |e| ≤ nn)
    (hle : |s| ≤ Real.exp (-(t / 4 * nn)))
    (heq : 8 * nn ≤ N → s = Real.exp (-(t / 2 * nn)) *
      Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) :
    |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn))) + N * t * c * Real.exp (-(t / 2 * nn))| ≤
      (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by
  have hn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have hM : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < N := by linarith
  have htn : 0 ≤ t * nn := mul_nonneg ht.le hn0
  have hE4 : 0 < Real.exp (-(t / 4 * nn)) := Real.exp_pos _
  have hL0 : 0 < Real.exp (-(t / 2 * nn)) := Real.exp_pos _
  have hL : Real.exp (-(t / 2 * nn)) ≤ Real.exp (-(t / 4 * nn)) :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨h14, h24, h34⟩ := nat_pow_le_four nn
  have hn4 : (0 : ℝ) ≤ (nn : ℝ) ^ 4 := by positivity
  have he2 : e ^ 2 ≤ (nn : ℝ) ^ 2 := by
    rw [← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  by_cases h8 : 8 * nn ≤ N
  · rw [heq h8]
    obtain ⟨hX1, hX2⟩ := exponent_bound ht hc he hM (by exact_mod_cast h8)
    have hMinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hM0.ne'
    have hid : (N : ℝ) ^ 2 * (Real.exp (-(t / 2 * nn)) *
          Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2) - Real.exp (-(t / 2 * nn))) +
        N * t * c * Real.exp (-(t / 2 * nn)) =
        Real.exp (-(t / 2 * nn)) * ((N : ℝ) ^ 2 * (Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)
          - 1 - (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) + t / 2 * e ^ 2) := by
      linear_combination (-(N * t * c * Real.exp (-(t / 2 * nn))) +
        Real.exp (-(t / 2 * nn)) * (t / 2 * e ^ 2) * ((N : ℝ) * (N : ℝ)⁻¹ + 1)) * hMinv
    rw [hid]
    obtain ⟨X, hX⟩ : ∃ X, X = -(t * c) / N + t / 2 * e ^ 2 / N ^ 2 := ⟨_, rfl⟩
    rw [← hX] at hX1 hX2 ⊢
    have h1 := abs_exp_sub_one_sub_le X
    have h2 : Real.exp |X| ≤ Real.exp (3 / 16 * t * nn) := Real.exp_le_exp.mpr hX2
    have h3 : Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) ≤
        Real.exp (-(t / 4 * nn)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hNX : (N : ℝ) ^ 2 * X ^ 2 ≤ (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 := by
      have a1 : (N : ℝ) ^ 2 * X ^ 2 = ((N : ℝ) * |X|) ^ 2 := by rw [mul_pow, sq_abs]
      rw [a1]
      exact pow_le_pow_left₀ (by positivity) hX1 2
    have hA : |(N : ℝ) ^ 2 * (Real.exp X - 1 - X) + t / 2 * e ^ 2| ≤
        9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 * Real.exp (3 / 16 * t * nn) + t / 2 * (nn : ℝ) ^ 2 := by
      have hq : 0 ≤ t / 2 * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
      have a1 : (N : ℝ) ^ 2 * |Real.exp X - 1 - X| ≤ (N : ℝ) ^ 2 * (2 * X ^ 2 * Real.exp |X|) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have a2 : (N : ℝ) ^ 2 * (2 * X ^ 2 * Real.exp |X|) ≤
          2 * (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 * Real.exp (3 / 16 * t * nn) := by
        calc (N : ℝ) ^ 2 * (2 * X ^ 2 * Real.exp |X|) =
            2 * ((N : ℝ) ^ 2 * X ^ 2) * Real.exp |X| := by ring
          _ ≤ 2 * (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 * Real.exp (3 / 16 * t * nn) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNX two_pos.le) h2 (by positivity)
              (by positivity)
      have a3 : t / 2 * e ^ 2 ≤ t / 2 * (nn : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left he2 (by linarith)
      calc |(N : ℝ) ^ 2 * (Real.exp X - 1 - X) + t / 2 * e ^ 2|
          ≤ |(N : ℝ) ^ 2 * (Real.exp X - 1 - X)| + |t / 2 * e ^ 2| := abs_add_le _ _
        _ = (N : ℝ) ^ 2 * |Real.exp X - 1 - X| + t / 2 * e ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ)), abs_of_nonneg hq]
        _ ≤ 2 * (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 * Real.exp (3 / 16 * t * nn) +
            t / 2 * (nn : ℝ) ^ 2 := by linarith
        _ = 9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 * Real.exp (3 / 16 * t * nn) +
            t / 2 * (nn : ℝ) ^ 2 := by ring
    have hk1 : 0 ≤ 9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 := by positivity
    have hk2 : 0 ≤ t / 2 * (nn : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hk : 9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 + t / 2 * (nn : ℝ) ^ 2 ≤
        (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a1 := mul_le_mul_of_nonneg_left h24 (show (0 : ℝ) ≤ t / 2 by linarith)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 128 + 15 / 2 * t + 1 / 2 * t ^ 2 by linarith [sq_nonneg t]) hn4
      linarith
    rw [abs_mul, abs_of_pos hL0]
    calc Real.exp (-(t / 2 * nn)) * |(N : ℝ) ^ 2 * (Real.exp X - 1 - X) + t / 2 * e ^ 2|
        ≤ Real.exp (-(t / 2 * nn)) *
            (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 * Real.exp (3 / 16 * t * nn) +
              t / 2 * (nn : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA hL0.le
      _ = Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) *
            (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4) +
            Real.exp (-(t / 2 * nn)) * (t / 2 * (nn : ℝ) ^ 2) := by ring
      _ ≤ Real.exp (-(t / 4 * nn)) * (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4) +
            Real.exp (-(t / 4 * nn)) * (t / 2 * (nn : ℝ) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right h3 hk1) (mul_le_mul_of_nonneg_right hL hk2)
      _ = Real.exp (-(t / 4 * nn)) * (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 + t / 2 * (nn : ℝ) ^ 2) := by
          ring
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring
  · have h8' : (N : ℝ) < 8 * nn := by exact_mod_cast not_le.mp h8
    have hs : |s - Real.exp (-(t / 2 * nn))| ≤ 2 * Real.exp (-(t / 4 * nn)) := by
      calc |s - Real.exp (-(t / 2 * nn))| ≤ |s| + |Real.exp (-(t / 2 * nn))| := abs_sub _ _
        _ = |s| + Real.exp (-(t / 2 * nn)) := by rw [abs_of_pos hL0]
        _ ≤ 2 * Real.exp (-(t / 4 * nn)) := by linarith
    have hN2 : (N : ℝ) ^ 2 ≤ 64 * (nn : ℝ) ^ 2 := by
      have a1 := pow_le_pow_left₀ hM0.le h8'.le 2
      linarith [show (8 * (nn : ℝ)) ^ 2 = 64 * (nn : ℝ) ^ 2 by ring]
    have hA : |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn)))| ≤
        64 * (nn : ℝ) ^ 2 * (2 * Real.exp (-(t / 4 * nn))) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
      exact mul_le_mul hN2 hs (abs_nonneg _) (by positivity)
    have hB : |(N : ℝ) * t * c * Real.exp (-(t / 2 * nn))| ≤
        8 * nn * t * (nn : ℝ) ^ 2 * Real.exp (-(t / 4 * nn)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hM0, abs_of_pos ht, abs_of_pos hL0]
      have a1 : (N : ℝ) * t ≤ 8 * nn * t := mul_le_mul_of_nonneg_right h8'.le ht.le
      have h8t : 0 ≤ 8 * (nn : ℝ) * t := mul_nonneg (by positivity) ht.le
      have a2 : (N : ℝ) * t * |c| ≤ 8 * nn * t * (nn : ℝ) ^ 2 :=
        mul_le_mul a1 hc (abs_nonneg _) h8t
      exact mul_le_mul a2 hL hL0.le (mul_nonneg h8t (sq_nonneg _))
    have hk : 128 * (nn : ℝ) ^ 2 + 8 * t * (nn : ℝ) ^ 3 ≤
        (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a1 := mul_le_mul_of_nonneg_left h34 (show (0 : ℝ) ≤ 8 * t by linarith)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 5 * t ^ 2 by positivity) hn4
      linarith
    calc |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn))) + N * t * c * Real.exp (-(t / 2 * nn))|
        ≤ |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn)))| +
            |(N : ℝ) * t * c * Real.exp (-(t / 2 * nn))| := abs_add_le _ _
      _ ≤ 64 * (nn : ℝ) ^ 2 * (2 * Real.exp (-(t / 4 * nn))) +
            8 * nn * t * (nn : ℝ) ^ 2 * Real.exp (-(t / 4 * nn)) := add_le_add hA hB
      _ = Real.exp (-(t / 4 * nn)) * (128 * (nn : ℝ) ^ 2 + 8 * t * (nn : ℝ) ^ 3) := by ring
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring

/-! ## Dominated convergence -/

section Abstract

variable {β : Type*} {n : β → ℕ} {C D : β → ℝ} {S : ℕ → β → ℝ} {t : ℝ}

/-- Powers of the size against `e^{-a n}` are summable once `e^{-tn/8}` is, for `a ≥ t/4`. -/
theorem summable_pow_mul_exp (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (k : ℕ) {a : ℝ} (ha : t / 4 ≤ a) :
    Summable fun d => (n d : ℝ) ^ k * Real.exp (-(a * n d)) := by
  have ha0 : 0 < a := by linarith
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
    (hsum.mul_left (k ! * (2 / a) ^ k))
  have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_right ha hn
  calc (n d : ℝ) ^ k * Real.exp (-(a * n d)) ≤ k ! * (2 / a) ^ k * Real.exp (-(a / 2 * n d)) :=
        pow_mul_exp_neg_le k ha0 hn
    _ ≤ k ! * (2 / a) ^ k * Real.exp (-(t / 8 * n d)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg zero_le_two ha0.le) k))

theorem summable_weight (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d))) :
    Summable fun d => Real.exp (-(t / 2 * n d)) := by
  refine Summable.of_nonneg_of_le (fun d => (Real.exp_pos _).le) (fun d => ?_) hsum
  have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
  have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
  exact Real.exp_le_exp.mpr (by linarith)

theorem summable_content_weight (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) :
    Summable fun d => C d * Real.exp (-(t / 2 * n d)) := by
  refine Summable.of_norm_bounded (summable_pow_mul_exp ht hsum 2 (a := t / 2) (by linarith))
    fun d => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hC d) (Real.exp_pos _).le

/-- The limit at second order is a convergent sum. -/
theorem summable_second (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d) :
    Summable fun d => Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2) := by
  have h4 := summable_pow_mul_exp ht hsum 4 (a := t / 2) (by linarith)
  have h2 := summable_pow_mul_exp ht hsum 2 (a := t / 2) (by linarith)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((h4.mul_left (t ^ 2 / 2)).add (h2.mul_left (t / 2)))
  · have : 0 ≤ t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2 := by
      have a1 : 0 ≤ t ^ 2 * C d ^ 2 := by positivity
      have a2 : 0 ≤ t * D d ^ 2 := mul_nonneg ht.le (sq_nonneg _)
      linarith
    exact mul_nonneg (Real.exp_pos _).le this
  · have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
    have hC2 : C d ^ 2 ≤ ((n d : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs (C d)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC d) 2
    have hD2 : D d ^ 2 ≤ (n d : ℝ) ^ 2 := by
      rw [← sq_abs (D d)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD d) 2
    have hE := Real.exp_pos (-(t / 2 * n d))
    have a1 : t ^ 2 * C d ^ 2 / 2 ≤ t ^ 2 / 2 * (n d : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hC2 (sq_nonneg t)
      linarith
    have a2 : t * D d ^ 2 / 2 ≤ t / 2 * (n d : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hD2 ht.le
      linarith
    have a3 := add_le_add a1 a2
    calc Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2)
        ≤ Real.exp (-(t / 2 * n d)) * (t ^ 2 / 2 * (n d : ℝ) ^ 4 + t / 2 * (n d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left a3 hE.le
      _ = t ^ 2 / 2 * ((n d : ℝ) ^ 4 * Real.exp (-(t / 2 * n d))) +
            t / 2 * ((n d : ℝ) ^ 2 * Real.exp (-(t / 2 * n d))) := by ring

/-- **First order.** Under the hypotheses of the file, `N (∑ S_N - ∑ L) → -t ∑ C L`. -/
theorem tendsto_first_correction (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (∑' d, S N d - ∑' d, Real.exp (-(t / 2 * n d)))) atTop
      (𝓝 (-t * ∑' d, C d * Real.exp (-(t / 2 * n d)))) := by
  have hL := summable_weight ht hsum
  have hS : ∀ N : ℕ, 1 ≤ N → Summable (S N) := fun N hN =>
    Summable.of_norm_bounded hsum fun d => by
      rw [Real.norm_eq_abs]
      have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
      have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
      exact (hle N hN d).trans (Real.exp_le_exp.mpr (by linarith))
  have hG := (summable_pow_mul_exp ht hsum 4 (a := t / 4) le_rfl).mul_left
    (128 + 8 * t + 5 * t ^ 2)
  have hlim : ∀ d, Tendsto (fun N : ℕ => (N : ℝ) * (S N d - Real.exp (-(t / 2 * n d)))) atTop
      (𝓝 (-t * C d * Real.exp (-(t / 2 * n d)))) := by
    intro d
    have hx : Tendsto (fun N : ℕ => (N : ℝ) * (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
        atTop (𝓝 (-(t * C d))) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (t / 2 * D d ^ 2)).const_add (-(t * C d))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
      linear_combination (-(-(t * C d) + t / 2 * D d ^ 2 / N)) * hNN
    have h1 := (tendsto_mul_exp_sub_one hx).const_mul (Real.exp (-(t / 2 * n d)))
    rw [show Real.exp (-(t / 2 * n d)) * -(t * C d) = -t * C d * Real.exp (-(t / 2 * n d)) by
      ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (8 * n d))] with N hN
    rw [heq N (le_of_max_le_left hN) d (le_of_max_le_right hN)]
    ring
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d,
      ‖(N : ℝ) * (S N d - Real.exp (-(t / 2 * n d)))‖ ≤
        (128 + 8 * t + 5 * t ^ 2) * ((n d : ℝ) ^ 4 * Real.exp (-(t / 4 * n d))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    rw [Real.norm_eq_abs]
    exact dom_first ht hN (hC d) (hD d) (hle N hN d) (heq N hN d)
  have key := tendsto_tsum_of_dominated_convergence hG hlim hbound
  have e : ∑' d, -t * C d * Real.exp (-(t / 2 * n d)) =
      -t * ∑' d, C d * Real.exp (-(t / 2 * n d)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun d => by ring
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [tsum_mul_left, (hS N hN).tsum_sub hL]

/-- **Second order.** If moreover `∑ C L = 0`, then `N² (∑ S_N - ∑ L) → ∑ L (t² C²/2 + t D²/2)`. -/
theorem tendsto_second_correction (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (hsym : ∑' d, C d * Real.exp (-(t / 2 * n d)) = 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (∑' d, S N d - ∑' d, Real.exp (-(t / 2 * n d)))) atTop
      (𝓝 (∑' d, Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2))) := by
  have hL := summable_weight ht hsum
  have hCL := summable_content_weight ht hsum hC
  have hS : ∀ N : ℕ, 1 ≤ N → Summable (S N) := fun N hN =>
    Summable.of_norm_bounded hsum fun d => by
      rw [Real.norm_eq_abs]
      have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
      have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
      exact (hle N hN d).trans (Real.exp_le_exp.mpr (by linarith))
  have hG := (summable_pow_mul_exp ht hsum 4 (a := t / 4) le_rfl).mul_left
    (128 + 8 * t + 5 * t ^ 2)
  have hlim : ∀ d, Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
      N * t * C d * Real.exp (-(t / 2 * n d))) atTop
      (𝓝 (Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2))) := by
    intro d
    have hx : Tendsto (fun N : ℕ => (N : ℝ) * (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
        atTop (𝓝 (-(t * C d))) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (t / 2 * D d ^ 2)).const_add (-(t * C d))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
      linear_combination (-(-(t * C d) + t / 2 * D d ^ 2 / N)) * hNN
    have hx' : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2) -
        N * -(t * C d)) atTop (𝓝 (t / 2 * D d ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
      linear_combination (t * C d * N - t / 2 * D d ^ 2 * ((N : ℝ) * (N : ℝ)⁻¹ + 1)) * hNN
    have h1 := (tendsto_sq_mul_exp_sub_one hx hx').const_mul (Real.exp (-(t / 2 * n d)))
    rw [show Real.exp (-(t / 2 * n d)) * ((-(t * C d)) ^ 2 / 2 + t / 2 * D d ^ 2) =
      Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (8 * n d))] with N hN
    rw [heq N (le_of_max_le_left hN) d (le_of_max_le_right hN)]
    ring
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d,
      ‖(N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
          N * t * C d * Real.exp (-(t / 2 * n d))‖ ≤
        (128 + 8 * t + 5 * t ^ 2) * ((n d : ℝ) ^ 4 * Real.exp (-(t / 4 * n d))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    rw [Real.norm_eq_abs]
    exact dom_second ht hN (hC d) (hD d) (hle N hN d) (heq N hN d)
  have key := tendsto_tsum_of_dominated_convergence hG hlim hbound
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hA : Summable fun d => (N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) :=
    ((hS N hN).sub hL).mul_left _
  have e2 : ∑' d, ((N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
        N * t * C d * Real.exp (-(t / 2 * n d))) =
      ∑' d, (N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
        N * t * ∑' d, C d * Real.exp (-(t / 2 * n d)) := by
    rw [← tsum_mul_left, ← hA.tsum_add (hCL.mul_left _)]
    exact tsum_congr fun d => by ring
  rw [e2, hsym, mul_zero, add_zero, tsum_mul_left, (hS N hN).tsum_sub hL]

end Abstract

end
end Theory.EuclideanWord.Strings
