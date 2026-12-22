import math.EuclideanWordTorusExpansion
import math.EuclideanWordTorusOrdersPoly

/-!
# The `1/N` expansion to every order, for a family of exponential sums

Row 7z expanded a sum `Z_N = ∑_d S_N(d)` to second order in `1/N`, for the summands of the SU(N)
torus partition function. This file proves the expansion to every order, under the same
hypotheses as `tendsto_second_correction` without its symmetry hypothesis. The index `d` carries a
size `n d : ℕ` and two real numbers `C d`, `D d` with `|C d| ≤ (n d)²` and `|D d| ≤ n d`, and for
`t > 0`:

* `∑_d e^{-t (n d)/8}` converges (`hsum`);
* `|S_N(d)| ≤ e^{-t (n d)/4}` for all `N ≥ 1` and all `d` (`hle`);
* `S_N(d) = e^{-t (n d)/2} · exp (-t (C d)/N + t (D d)²/(2N²))` once `8 (n d) ≤ N` (`heq`).

Write `L d = e^{-t (n d)/2}` and `orderCoef t n C D j = ∑_d L d · p_j(C d, D d)`, where
`p_j = orderPoly t · · j` is the coefficient of `zʲ` in `exp (-t c z + (t e²/2) z²)`
(`hasSum_orderPoly`).

* `summable_of_weight_bound`: `∑_d S_N(d)` converges for every `N ≥ 1`.
* `summable_orderPoly`: the sum defining `orderCoef t n C D j` converges, for every `j`.
* `abs_orders_remainder_le`: for every `h` and every `N ≥ 1`,

    `|Z_N - ∑_{j<h} orderCoef j / Nʲ| ≤ K_h / Nʰ`,
    `K_h = ∑_d 8ʰ (2 + h²) (1 + t)^{2h} (1 + n d)^{5h} e^{-t (n d)/4}`.

  `exists_orders_bound` states this with an unspecified constant.
* `tendsto_orders`: for every `h`, `Nʰ (Z_N - ∑_{j<h} orderCoef j / Nʲ) → orderCoef h`.

The proof bounds one summand at a time, uniformly in `N ≥ 1` (`dom_order`). Where `8 (n d) ≤ N`
the summand is given by the exact formula, and the truncation error of `exp (a z + b z²)` at
`z = 1/N` is at most `N⁻ʰ` times a polynomial in `n d` times the exponential of the exponent with
its coefficients replaced by their absolute values (`abs_exp_quad_sub_le`). That exponent is at
most `3 t (n d)/16`, so the weight `e^{-t (n d)/2}` leaves a factor `e^{-t (n d)/4}`. Where
`N < 8 (n d)` both the summand and the truncated series are bounded crudely, and
`1 ≤ (8 (1 + n d)/N)ʰ` supplies the factor `N⁻ʰ`. Summing over `d` gives the remainder bound, and
the limit at order `h` follows from the remainder bound at order `h + 1`.

This is an asymptotic expansion: for each fixed `h` the remainder is `O(N⁻ʰ)`, with a constant
`K_h` that depends on `h`. Nothing is claimed about convergence of `∑_j orderCoef j / Nʲ`.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat

/-! ## Bounds for one summand -/

/-- With `|c| ≤ n²` and `|e| ≤ n`, the two coefficients `-(t c)` and `t e²/2` of the exponent are
at most `(1 + t) (1 + n)²` in absolute value, and this bound is at least `1`. -/
theorem coeff_bounds {t c e : ℝ} {nn : ℕ} (ht : 0 < t) (hc : |c| ≤ (nn : ℝ) ^ 2)
    (he : |e| ≤ nn) :
    1 ≤ (1 + t) * (1 + (nn : ℝ)) ^ 2 ∧ |-(t * c)| ≤ (1 + t) * (1 + (nn : ℝ)) ^ 2 ∧
      |t * e ^ 2 / 2| ≤ (1 + t) * (1 + (nn : ℝ)) ^ 2 := by
  have hn : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have hw : (1 : ℝ) ≤ (1 + (nn : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have hw0 : (0 : ℝ) ≤ (1 + (nn : ℝ)) ^ 2 := by linarith
  have ht1 : t ≤ 1 + t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (1 + t) * (1 + (nn : ℝ)) ^ 2 := mul_le_mul (by linarith) hw zero_le_one (by linarith)
  · have hcw : |c| ≤ (1 + (nn : ℝ)) ^ 2 := by nlinarith
    rw [abs_neg, abs_mul, abs_of_pos ht]
    calc t * |c| ≤ t * (1 + (nn : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hcw ht.le
      _ ≤ (1 + t) * (1 + (nn : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right ht1 hw0
  · have he2 : e ^ 2 ≤ (1 + (nn : ℝ)) ^ 2 := by
      have h1 : |e| ^ 2 ≤ (nn : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg e) he 2
      rw [sq_abs] at h1
      nlinarith
    have h0 : 0 ≤ t * e ^ 2 / 2 := by positivity
    rw [abs_of_nonneg h0]
    calc t * e ^ 2 / 2 ≤ t * e ^ 2 := by linarith
      _ ≤ t * (1 + (nn : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left he2 ht.le
      _ ≤ (1 + t) * (1 + (nn : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right ht1 hw0

/-- `|p_j(c, e)| ≤ (j + 1) ((1 + t) (1 + n)²)ʲ` when `|c| ≤ n²` and `|e| ≤ n`. -/
theorem abs_orderPoly_le {t c e : ℝ} {nn : ℕ} (ht : 0 < t) (hc : |c| ≤ (nn : ℝ) ^ 2)
    (he : |e| ≤ nn) (j : ℕ) :
    |orderPoly t c e j| ≤ (j + 1) * ((1 + t) * (1 + (nn : ℝ)) ^ 2) ^ j := by
  obtain ⟨hU, ha, hb⟩ := coeff_bounds ht hc he
  rw [orderPoly_eq]
  exact abs_quadExpCoeff_le ha hb hU j

/-- Where `8 n ≤ M`, the exponent with both coefficients replaced by their absolute values is at
most `3 t n/16`. -/
theorem exponent_abs_bound {t c e M nn : ℝ} (ht : 0 < t) (hc : |c| ≤ nn ^ 2) (he : |e| ≤ nn)
    (hM : 1 ≤ M) (h8 : 8 * nn ≤ M) :
    |-(t * c)| * M⁻¹ + |t * e ^ 2 / 2| * M⁻¹ ^ 2 ≤ 3 / 16 * t * nn := by
  have hc' : |(-|c|)| ≤ nn ^ 2 := by
    rw [abs_neg, abs_abs]
    exact hc
  have h := (exponent_bound ht hc' he hM h8).2
  have h0 : 0 ≤ t * e ^ 2 / 2 := by positivity
  have e1 : |-(t * c)| * M⁻¹ + |t * e ^ 2 / 2| * M⁻¹ ^ 2 =
      -(t * -|c|) / M + t / 2 * e ^ 2 / M ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_pos ht, abs_of_nonneg h0]
    ring
  rw [e1]
  exact (le_abs_self _).trans h

/-- Arithmetic for the region where the exact formula holds. -/
private theorem exact_region_arith {L X E4 P G : ℝ} (H : ℝ) (hL : 0 ≤ L) (hLX : L * X ≤ E4)
    (hLE : L ≤ E4) (hP : 1 ≤ P) (hG : 1 ≤ G) :
    L * ((P + P) * X + H * P * (H * P)) ≤ G * ((2 + H ^ 2) * (P * P)) * E4 := by
  have hE4 : 0 ≤ E4 := hL.trans hLE
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hP1 : (0 : ℝ) ≤ P - 1 := by linarith
  have h2 : (P + P) * (L * X) ≤ (P + P) * E4 := mul_le_mul_of_nonneg_left hLX (by linarith)
  have h3 : L * (H * P * (H * P)) ≤ E4 * (H * P * (H * P)) :=
    mul_le_mul_of_nonneg_right hLE (mul_self_nonneg _)
  have h4 : (P + P) * E4 + E4 * (H * P * (H * P)) ≤ (2 + H ^ 2) * (P * P) * E4 := by
    nlinarith [mul_nonneg hE4 (mul_nonneg hP0 hP1)]
  have h5 : (2 + H ^ 2) * (P * P) * E4 ≤ G * ((2 + H ^ 2) * (P * P) * E4) :=
    le_mul_of_one_le_left (by positivity) hG
  calc L * ((P + P) * X + H * P * (H * P))
      = (P + P) * (L * X) + L * (H * P * (H * P)) := by ring
    _ ≤ (P + P) * E4 + E4 * (H * P * (H * P)) := add_le_add h2 h3
    _ ≤ (2 + H ^ 2) * (P * P) * E4 := h4
    _ ≤ G * ((2 + H ^ 2) * (P * P) * E4) := h5
    _ = G * ((2 + H ^ 2) * (P * P)) * E4 := by ring

/-- Arithmetic for the region where only the crude bounds are used. -/
private theorem crude_region_arith {s L V E4 P H Z : ℝ} (hs : |s| ≤ E4) (hL0 : 0 ≤ L) (hLE : L ≤ E4)
    (hV : |V| ≤ H ^ 2 * P) (hP : 1 ≤ P) (hZ : 1 ≤ Z) :
    |s - L * V| ≤ Z * ((2 + H ^ 2) * (P * P) * E4) := by
  have hE4 : 0 ≤ E4 := (abs_nonneg s).trans hs
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hP1 : (0 : ℝ) ≤ P - 1 := by linarith
  have h1 : |s - L * V| ≤ |s| + L * |V| := by
    calc |s - L * V| ≤ |s| + |L * V| := abs_sub _ _
      _ = |s| + L * |V| := by rw [abs_mul, abs_of_nonneg hL0]
  have h2 : L * |V| ≤ E4 * (H ^ 2 * P) := mul_le_mul hLE hV (abs_nonneg _) hE4
  have h3 : E4 + E4 * (H ^ 2 * P) ≤ (2 + H ^ 2) * (P * P) * E4 := by
    nlinarith [mul_nonneg hE4 (mul_nonneg hP0 hP1), mul_nonneg hE4 hP1,
      mul_nonneg (mul_nonneg hE4 (sq_nonneg H)) (mul_nonneg hP0 hP1)]
  have h4 : (2 + H ^ 2) * (P * P) * E4 ≤ Z * ((2 + H ^ 2) * (P * P) * E4) :=
    le_mul_of_one_le_left (by positivity) hZ
  calc |s - L * V| ≤ |s| + L * |V| := h1
    _ ≤ E4 + E4 * (H ^ 2 * P) := add_le_add hs h2
    _ ≤ (2 + H ^ 2) * (P * P) * E4 := h3
    _ ≤ Z * ((2 + H ^ 2) * (P * P) * E4) := h4

/-- **The pointwise remainder at order `h`.** A summand `s` that is at most `e^{-t n/4}` in
absolute value, and equal to `e^{-t n/2} exp (-t c/N + t e²/(2N²))` once `8 n ≤ N`, differs from
`e^{-t n/2} ∑_{j<h} p_j(c, e)/Nʲ` by at most `N⁻ʰ` times
`8ʰ (2 + h²) (1 + t)^{2h} (1 + n)^{5h} e^{-t n/4}`, for every `N ≥ 1`. -/
theorem dom_order {t c e s : ℝ} {nn N : ℕ} (h : ℕ) (ht : 0 < t) (hN : 1 ≤ N)
    (hc : |c| ≤ (nn : ℝ) ^ 2) (he : |e| ≤ nn) (hle : |s| ≤ Real.exp (-(t / 4 * nn)))
    (heq : 8 * nn ≤ N → s = Real.exp (-(t / 2 * nn)) *
      Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) :
    |s - Real.exp (-(t / 2 * nn)) * ∑ j ∈ range h, orderPoly t c e j / (N : ℝ) ^ j| ≤
      (8 ^ h * (2 + (h : ℝ) ^ 2) * (1 + t) ^ (2 * h)) *
        ((1 + (nn : ℝ)) ^ (5 * h) * Real.exp (-(t / 4 * nn))) / (N : ℝ) ^ h := by
  have hn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have htn : 0 ≤ t * (nn : ℝ) := mul_nonneg ht.le hn0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hLE : Real.exp (-(t / 2 * nn)) ≤ Real.exp (-(t / 4 * nn)) :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hU1, ha, hb⟩ := coeff_bounds ht hc he
  -- name the pieces, so that `ring` and `linarith` see them as atoms
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 + (nn : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + t := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = T * w ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = -(t * c) := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = t * e ^ 2 / 2 := ⟨_, rfl⟩
  rw [← hT, ← hw, ← hU] at hU1 ha hb
  rw [← ha'] at ha
  rw [← hb'] at hb
  have hw1 : 1 ≤ w := by
    rw [hw]
    linarith
  have hz0 : 0 ≤ z := by
    rw [hz]
    positivity
  have hz1 : z ≤ 1 := by
    rw [hz]
    exact inv_le_one_of_one_le₀ hNr
  have hsum : ∑ j ∈ range h, orderPoly t c e j / (N : ℝ) ^ j =
      ∑ j ∈ range h, quadExpCoeff a b j * z ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [orderPoly_eq, ha', hb', hz, inv_pow, div_eq_mul_inv]
  have hUh : U ^ h = T ^ h * w ^ (2 * h) := by rw [hU, mul_pow, ← pow_mul]
  have key : |s - Real.exp (-(t / 2 * nn)) * ∑ j ∈ range h, quadExpCoeff a b j * z ^ j| ≤
      z ^ h * (8 ^ h * w ^ h) *
        ((2 + (h : ℝ) ^ 2) * (U ^ h * U ^ h) * Real.exp (-(t / 4 * nn))) := by
    by_cases h8 : 8 * nn ≤ N
    · -- the exact formula holds
      have h8r : 8 * (nn : ℝ) ≤ N := by exact_mod_cast h8
      have hexp : -(t * c) / (N : ℝ) + t / 2 * e ^ 2 / (N : ℝ) ^ 2 = a * z + b * z ^ 2 := by
        rw [ha', hb', hz]
        ring
      have hs : s = Real.exp (-(t / 2 * nn)) * Real.exp (a * z + b * z ^ 2) := by
        rw [← hexp]
        exact heq h8
      have hexpo : |a| * z + |b| * z ^ 2 ≤ 3 / 16 * t * nn := by
        rw [ha', hb', hz]
        exact exponent_abs_bound ht hc he hNr h8r
      have hLX : Real.exp (-(t / 2 * nn)) * Real.exp (|a| * z + |b| * z ^ 2) ≤
          Real.exp (-(t / 4 * nn)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hA : |a| ^ h ≤ U ^ h := pow_le_pow_left₀ (abs_nonneg a) ha h
      have hB : |b| ^ h ≤ U ^ h := pow_le_pow_left₀ (abs_nonneg b) hb h
      have hSA : ∑ i ∈ range h, |a| ^ i / (i ! : ℝ) ≤ h * U ^ h :=
        sum_range_div_factorial_le (abs_nonneg a) ha hU1 h
      have hSB : ∑ l ∈ range h, |b| ^ l / (l ! : ℝ) ≤ h * U ^ h :=
        sum_range_div_factorial_le (abs_nonneg b) hb hU1 h
      have hP0 : (0 : ℝ) ≤ U ^ h := pow_nonneg (by linarith) h
      have hinner : (|a| ^ h + |b| ^ h) * Real.exp (|a| * z + |b| * z ^ 2) +
          (∑ i ∈ range h, |a| ^ i / (i ! : ℝ)) * ∑ l ∈ range h, |b| ^ l / (l ! : ℝ) ≤
          (U ^ h + U ^ h) * Real.exp (|a| * z + |b| * z ^ 2) + h * U ^ h * (h * U ^ h) :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add hA hB) (Real.exp_pos _).le)
          (mul_le_mul hSA hSB (Finset.sum_nonneg fun l _ => by positivity)
            (mul_nonneg (Nat.cast_nonneg h) hP0))
      have hD := (abs_exp_quad_sub_le a b hz0 hz1 h).trans
        (mul_le_mul_of_nonneg_left hinner (pow_nonneg hz0 h))
      have hG : 1 ≤ (8 : ℝ) ^ h * w ^ h := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      have harith := exact_region_arith (h : ℝ) (Real.exp_pos (-(t / 2 * nn))).le hLX hLE
        (one_le_pow₀ hU1 : 1 ≤ U ^ h) hG
      have hfact : s - Real.exp (-(t / 2 * nn)) * ∑ j ∈ range h, quadExpCoeff a b j * z ^ j =
          Real.exp (-(t / 2 * nn)) *
            (Real.exp (a * z + b * z ^ 2) - ∑ j ∈ range h, quadExpCoeff a b j * z ^ j) := by
        rw [hs]
        ring
      rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(t / 2 * nn)) *
            |Real.exp (a * z + b * z ^ 2) - ∑ j ∈ range h, quadExpCoeff a b j * z ^ j|
          ≤ Real.exp (-(t / 2 * nn)) * (z ^ h * ((U ^ h + U ^ h) *
              Real.exp (|a| * z + |b| * z ^ 2) + h * U ^ h * (h * U ^ h))) :=
            mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
        _ = z ^ h * (Real.exp (-(t / 2 * nn)) * ((U ^ h + U ^ h) *
              Real.exp (|a| * z + |b| * z ^ 2) + h * U ^ h * (h * U ^ h))) := by ring
        _ ≤ z ^ h * (8 ^ h * w ^ h * ((2 + (h : ℝ) ^ 2) * (U ^ h * U ^ h)) *
              Real.exp (-(t / 4 * nn))) :=
            mul_le_mul_of_nonneg_left harith (pow_nonneg hz0 h)
        _ = z ^ h * (8 ^ h * w ^ h) *
              ((2 + (h : ℝ) ^ 2) * (U ^ h * U ^ h) * Real.exp (-(t / 4 * nn))) := by ring
    · -- crude bounds; `N < 8 n` supplies the factor `N⁻ʰ`
      have hlt : (N : ℝ) ≤ 8 * w := by
        have h8r : (N : ℝ) < 8 * (nn : ℝ) := by exact_mod_cast not_le.mp h8
        rw [hw]
        linarith
      have hZ : 1 ≤ z ^ h * (8 ^ h * w ^ h) := by
        have h1 : 1 ≤ z * (8 * w) := by
          rw [hz, inv_mul_eq_div, le_div_iff₀ hNpos, one_mul]
          exact hlt
        calc (1 : ℝ) ≤ (z * (8 * w)) ^ h := one_le_pow₀ h1
          _ = z ^ h * (8 ^ h * w ^ h) := by rw [mul_pow, mul_pow]
      exact crude_region_arith hle (Real.exp_pos _).le hLE
        (abs_sum_quadExpCoeff_le ha hb hU1 hz0 hz1 h) (one_le_pow₀ hU1) hZ
  rw [hsum, ← hT, ← hw]
  refine key.trans (le_of_eq ?_)
  rw [hUh, hz]
  ring

/-! ## The expansion -/

section Abstract

variable {β : Type*} {n : β → ℕ} {C D : β → ℝ} {S : ℕ → β → ℝ} {t : ℝ}

/-- `∑_d (1 + n d)ᵏ e^{-a (n d)}` converges for every `k`, when `a ≥ t/4`. -/
theorem summable_succ_pow_mul_exp (ht : 0 < t)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d))) (k : ℕ) {a : ℝ} (ha : t / 4 ≤ a) :
    Summable fun d => (1 + (n d : ℝ)) ^ k * Real.exp (-(a * n d)) := by
  have ha0 : 0 < a := by linarith
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
    (hsum.mul_left (Real.exp a * (k ! * (2 / a) ^ k)))
  have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_right ha hn
  have hx : (0 : ℝ) ≤ 1 + n d := by linarith
  have hc0 : (0 : ℝ) ≤ k ! * (2 / a) ^ k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg zero_le_two ha0.le) k)
  have e1 : Real.exp (-(a * n d)) = Real.exp a * Real.exp (-(a * (1 + n d))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (1 + (n d : ℝ)) ^ k * Real.exp (-(a * n d))
      = Real.exp a * ((1 + (n d : ℝ)) ^ k * Real.exp (-(a * (1 + n d)))) := by
        rw [e1]
        ring
    _ ≤ Real.exp a * (k ! * (2 / a) ^ k * Real.exp (-(a / 2 * (1 + n d)))) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le k ha0 hx) (Real.exp_pos a).le
    _ ≤ Real.exp a * (k ! * (2 / a) ^ k * Real.exp (-(t / 8 * n d))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc0) (Real.exp_pos a).le
    _ = Real.exp a * (k ! * (2 / a) ^ k) * Real.exp (-(t / 8 * n d)) := by ring

/-- The sum `∑_d S_N(d)` converges for every `N ≥ 1`. -/
theorem summable_of_weight_bound (ht : 0 < t)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d))) {N : ℕ} (hN : 1 ≤ N) :
    Summable fun d => S N d :=
  Summable.of_norm_bounded hsum fun d => by
    rw [Real.norm_eq_abs]
    have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
    have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
    exact (hle N hN d).trans (Real.exp_le_exp.mpr (by linarith))

/-- The coefficient of `N⁻ʲ` in the expansion of `∑_d S_N(d)`: the sum over `d` of the limiting
weight `e^{-t (n d)/2}` times the polynomial `p_j` at `(C d, D d)`. -/
def orderCoef (t : ℝ) (n : β → ℕ) (C D : β → ℝ) (j : ℕ) : ℝ :=
  ∑' d, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j

/-- The sum defining the coefficient of `N⁻ʲ` converges, for every `j`. -/
theorem summable_orderPoly (ht : 0 < t) (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2)
    (hD : ∀ d, |D d| ≤ n d) (hsum : Summable fun d => Real.exp (-(t / 8 * n d))) (j : ℕ) :
    Summable fun d => Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j := by
  have hmaj := (summable_succ_pow_mul_exp ht hsum (2 * j) (a := t / 2) (by linarith)).mul_left
    ((j + 1 : ℝ) * (1 + t) ^ j)
  refine Summable.of_norm_bounded hmaj fun d => ?_
  have hp := abs_orderPoly_le ht (hC d) (hD d) j
  rw [mul_pow, ← pow_mul] at hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(t / 2 * n d)) * |orderPoly t (C d) (D d) j|
      ≤ Real.exp (-(t / 2 * n d)) * ((j + 1) * ((1 + t) ^ j * (1 + (n d : ℝ)) ^ (2 * j))) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ = (j + 1 : ℝ) * (1 + t) ^ j *
          ((1 + (n d : ℝ)) ^ (2 * j) * Real.exp (-(t / 2 * n d))) := by ring

/-- **The remainder at order `h`, uniformly in `N`.** For every `h` and every `N ≥ 1`, the sum
`∑_d S_N(d)` differs from `∑_{j<h} orderCoef j / Nʲ` by at most `K_h / Nʰ`, with the explicit
constant `K_h = ∑_d 8ʰ (2 + h²) (1 + t)^{2h} (1 + n d)^{5h} e^{-t (n d)/4}`. -/
theorem abs_orders_remainder_le (ht : 0 < t) (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2)
    (hD : ∀ d, |D d| ≤ n d) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |∑' d, S N d - ∑ j ∈ range h, orderCoef t n C D j / (N : ℝ) ^ j| ≤
      (∑' d, (8 ^ h * (2 + (h : ℝ) ^ 2) * (1 + t) ^ (2 * h)) *
        ((1 + (n d : ℝ)) ^ (5 * h) * Real.exp (-(t / 4 * n d)))) / (N : ℝ) ^ h := by
  have hg : Summable fun d => (8 ^ h * (2 + (h : ℝ) ^ 2) * (1 + t) ^ (2 * h)) *
      ((1 + (n d : ℝ)) ^ (5 * h) * Real.exp (-(t / 4 * n d))) :=
    (summable_succ_pow_mul_exp ht hsum (5 * h) (a := t / 4) le_rfl).mul_left _
  have hS : Summable fun d => S N d := summable_of_weight_bound ht hsum hle hN
  have hP : ∀ j ∈ range h, Summable fun d =>
      Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j / (N : ℝ) ^ j :=
    fun j _ => (summable_orderPoly ht hC hD hsum j).div_const _
  have hpt : ∀ d,
      ∑ j ∈ range h, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j / (N : ℝ) ^ j =
        Real.exp (-(t / 2 * n d)) * ∑ j ∈ range h, orderPoly t (C d) (D d) j / (N : ℝ) ^ j := by
    intro d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc]
  have hT : Summable fun d =>
      Real.exp (-(t / 2 * n d)) * ∑ j ∈ range h, orderPoly t (C d) (D d) j / (N : ℝ) ^ j :=
    (summable_sum hP).congr hpt
  have hrew : ∑ j ∈ range h, orderCoef t n C D j / (N : ℝ) ^ j =
      ∑' d, Real.exp (-(t / 2 * n d)) *
        ∑ j ∈ range h, orderPoly t (C d) (D d) j / (N : ℝ) ^ j := by
    have e1 : ∀ j ∈ range h, orderCoef t n C D j / (N : ℝ) ^ j =
        ∑' d, Real.exp (-(t / 2 * n d)) * orderPoly t (C d) (D d) j / (N : ℝ) ^ j := by
      intro j _
      rw [orderCoef, tsum_div_const]
    rw [Finset.sum_congr rfl e1, ← Summable.tsum_finsetSum hP]
    exact tsum_congr hpt
  rw [hrew, ← Summable.tsum_sub hS hT, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (hg.hasSum.div_const _) fun d => by
    rw [Real.norm_eq_abs]
    exact dom_order h ht hN (hC d) (hD d) (hle N hN d) (heq N hN d)

/-- **The remainder at order `h` is `O(N⁻ʰ)`.** For every `h` there is a constant `K` with
`|∑_d S_N(d) - ∑_{j<h} orderCoef j / Nʲ| ≤ K / Nʰ` for all `N ≥ 1`. -/
theorem exists_orders_bound (ht : 0 < t) (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2)
    (hD : ∀ d, |D d| ≤ n d) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (h : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      |∑' d, S N d - ∑ j ∈ range h, orderCoef t n C D j / (N : ℝ) ^ j| ≤ K / (N : ℝ) ^ h :=
  ⟨_, fun _ hN => abs_orders_remainder_le ht hC hD hsum hle heq h hN⟩

/-- For nonzero `x`, `x (A - B) - c = x (A - (B + c/x))`. -/
private theorem mul_sub_sub_eq {x : ℝ} (hx : x ≠ 0) (A B c : ℝ) :
    x * (A - B) - c = x * (A - (B + c / x)) := by
  have hc : x * (c / x) = c := mul_div_cancel₀ c hx
  linear_combination hc

/-- **The expansion to every order.** Under the hypotheses of `tendsto_second_correction`, without
its symmetry hypothesis, for every `h`

  `Nʰ (∑_d S_N(d) - ∑_{j<h} orderCoef j / Nʲ) → orderCoef h`.

This is an asymptotic expansion; nothing is claimed about convergence of the series in `1/N`. -/
theorem tendsto_orders (ht : 0 < t) (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2)
    (hD : ∀ d, |D d| ≤ n d) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (h : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ h *
      (∑' d, S N d - ∑ j ∈ range h, orderCoef t n C D j / (N : ℝ) ^ j)) atTop
      (𝓝 (orderCoef t n C D h)) := by
  obtain ⟨K, hK⟩ := exists_orders_bound ht hC hD hsum hle heq (h + 1)
  refine tendsto_sub_nhds_zero_iff.mp ?_
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNh : (0 : ℝ) < (N : ℝ) ^ h := pow_pos (by linarith) h
  have hb := hK N hN
  rw [Finset.sum_range_succ] at hb
  rw [mul_sub_sub_eq hNh.ne', Real.norm_eq_abs, abs_mul, abs_of_pos hNh]
  refine (mul_le_mul_of_nonneg_left hb hNh.le).trans (le_of_eq ?_)
  rw [pow_succ, ← mul_div_assoc, mul_div_mul_left _ _ hNh.ne']

end Abstract

end
end Theory.EuclideanWord.Strings
