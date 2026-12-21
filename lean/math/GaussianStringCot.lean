import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Free Gaussian string I: the zero-point energy and the Lüscher term

A lattice string with `r` links between two fixed ends has `r - 1` interior sites. The Dirichlet
path Laplacian on them has eigenvalues `4 sin²(π j / (2r))`, `1 ≤ j ≤ r - 1`, so the normal-mode
frequencies in lattice units are `ω(r, j) = 2 sin(π j / (2r))` (`freq`). A string with two
transverse components (`D - 2 = 2`) has zero-point energy `2 · ∑ⱼ ω(r, j)/2`, that is
`E₀(r) = ∑_{j=1}^{r-1} ω(r, j)` (`zeroPoint`).

Main results.

* `zeroPoint_eq`: the closed form `E₀(r) = cot(π/(4r)) - 1` for `r ≥ 1`, by the telescoping identity
  `2 sin(x/2) sin(jx) = cos((j - 1/2)x) - cos((j + 1/2)x)` with `x = π/(2r)`.
* `abs_cot_sub_le`: `cot x = 1/x - x/3 + ρ(x)` with `|ρ(x)| ≤ x³` for `0 < x ≤ 1`. The proof uses
  Mathlib's fifth-order bound for the sine and fourth-order bound for the cosine; a remainder of
  order `x²` would not suffice, since the force multiplies it by `d²`.
* `abs_zeroTemp_sub_le`, `tendsto_zeroTemp`: at physical separation `R ≥ 1` and `d` links per unit
  length,

    `d² (cot(π/(4(Rd + 1))) - cot(π/(4Rd)) - 4/π) → π/(12 R²)`   as `d → ∞`,

  with the explicit error bound `(π/12 + π³/32)/d`. Here `4/π` is the linearly divergent part of
  `E₀(r + 1) - E₀(r)`; the bare tension of the model removes it. What remains is the Lüscher
  force `π (D - 2)/(24 R²) = π/(12 R²)` of the free string.

Everything here concerns a free (Gaussian) lattice string. Nothing is claimed about Yang–Mills
theory or any gauge theory.
-/

namespace Theory.GaussianString
noncomputable section
set_option autoImplicit false

open Real Filter Topology Finset

/-! ## Limits from explicit bounds -/

/-- A real sequence whose distance to `L` is eventually at most `C / d` converges to `L`. -/
theorem tendsto_of_abs_sub_le {f : ℕ → ℝ} {L C : ℝ}
    (h : ∀ᶠ d : ℕ in atTop, |f d - L| ≤ C / d) : Tendsto f atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [h] with d hd
  rwa [Real.norm_eq_abs]

/-! ## The cotangent near zero -/

/-- The Laurent expansion of the cotangent with an explicit cubic remainder:
`|cot x - (1/x - x/3)| ≤ x³` for `0 < x ≤ 1`. -/
theorem abs_cot_sub_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    |cot x - (1 / x - x / 3)| ≤ x ^ 3 := by
  have hax : |x| = x := abs_of_pos h0
  have hs := Real.sin_bound (x := x) (by rw [hax]; exact h1)
  have hc := Real.cos_bound (x := x) (by rw [hax]; exact h1)
  rw [hax] at hs hc
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have hsin : 5 * x / 6 ≤ sin x := by
    have h3 := sin_ge_sub_cube h0.le
    nlinarith [mul_le_mul_of_nonneg_left hx2 h0.le]
  have hsp : 0 < sin x := by linarith
  have hsne : sin x ≠ 0 := hsp.ne'
  have hxne : x ≠ 0 := h0.ne'
  have hxs : 0 < x * sin x := mul_pos h0 hsp
  have key : cot x - (1 / x - x / 3) =
      (x * (cos x - (1 - x ^ 2 / 2)) - (sin x - (x - x ^ 3 / 6)) - x ^ 5 / 18 +
        x ^ 2 / 3 * (sin x - (x - x ^ 3 / 6))) / (x * sin x) := by
    rw [cot_eq_cos_div_sin]
    field
  rw [key, abs_div, abs_of_pos hxs, div_le_iff₀ hxs]
  have e1 : |x * (cos x - (1 - x ^ 2 / 2))| ≤ x ^ 5 * (5 / 96) := by
    rw [abs_mul, abs_of_pos h0]
    calc x * |cos x - (1 - x ^ 2 / 2)| ≤ x * (x ^ 4 * (5 / 96)) :=
          mul_le_mul_of_nonneg_left hc h0.le
      _ = x ^ 5 * (5 / 96) := by ring
  have e2 : |x ^ 2 / 3 * (sin x - (x - x ^ 3 / 6))| ≤ x ^ 5 / 300 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ x ^ 2 / 3)]
    calc x ^ 2 / 3 * |sin x - (x - x ^ 3 / 6)| ≤ x ^ 2 / 3 * (x ^ 5 / 100) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = x ^ 5 * x ^ 2 / 300 := by ring
      _ ≤ x ^ 5 * 1 / 300 := by gcongr
      _ = x ^ 5 / 300 := by ring
  have a1 := abs_le.mp e1
  have a2 := abs_le.mp e2
  have a3 := abs_le.mp hs
  have hx5 : 0 ≤ x ^ 5 := by positivity
  have hb : x ^ 3 * (x * (5 * x / 6)) ≤ x ^ 3 * (x * sin x) := by gcongr
  rw [abs_le]
  constructor <;> linarith

/-! ## Normal modes and the zero-point energy -/

/-- Normal-mode frequency `ω(r, j) = 2 sin(π j / (2r))` of a lattice string with `r` links and
fixed ends, in lattice units: the square roots of the eigenvalues `4 sin²(π j/(2r))` of the
Dirichlet path Laplacian on the `r - 1` interior sites. -/
def freq (r j : ℕ) : ℝ := 2 * sin (π * j / (2 * r))

/-- Zero-point energy `E₀(r) = ∑_{j=1}^{r-1} ω(r, j)` of a string with two transverse
components (each mode contributes `ω/2` per component). -/
def zeroPoint (r : ℕ) : ℝ := ∑ j ∈ Ico 1 r, freq r j

theorem freq_pos {r j : ℕ} (hj : 1 ≤ j) (hjr : j < r) : 0 < freq r j := by
  unfold freq
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjr' : (j:ℝ) < r := by exact_mod_cast hjr
  have h1 : 0 < π * j / (2 * r) := div_pos (mul_pos pi_pos hj0) (by positivity)
  have h2 : π * j / (2 * r) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos pi_pos hr0, mul_lt_mul_of_pos_left hjr' pi_pos]
  linarith [sin_pos_of_pos_of_lt_pi h1 h2]

/-- Adding a link lowers every frequency: `ω(r + 1, j) < ω(r, j)` for `1 ≤ j ≤ r`. -/
theorem freq_succ_lt {r j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) : freq (r + 1) j < freq r j := by
  unfold freq
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjr' : (j:ℝ) ≤ r := by exact_mod_cast hjr
  push_cast
  have h1 : π * j / (2 * ((r:ℝ) + 1)) < π * j / (2 * r) :=
    div_lt_div_of_pos_left (mul_pos pi_pos hj0) (by positivity) (by linarith)
  have h2 : π * j / (2 * r) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hjr' pi_pos.le]
  have h3 : -(π / 2) ≤ π * j / (2 * ((r:ℝ) + 1)) := by
    have : 0 ≤ π * j / (2 * ((r:ℝ) + 1)) := by positivity
    linarith [pi_pos]
  linarith [sin_lt_sin_of_lt_of_le_pi_div_two h3 h2 h1]

/-- Telescoping: `2 sin y ∑_{i<n} sin(2(i+1)y) = cos y - cos((2n+1)y)`. -/
theorem two_sin_mul_sum (y : ℝ) (n : ℕ) :
    2 * sin y * ∑ i ∈ range n, sin (2 * ((i : ℝ) + 1) * y) =
      cos y - cos ((2 * (n : ℝ) + 1) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have e1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * y = 2 * ((n : ℝ) + 1) * y + y := by
      push_cast
      ring
    have e2 : (2 * (n : ℝ) + 1) * y = 2 * ((n : ℝ) + 1) * y - y := by ring
    rw [e1, e2, cos_add, cos_sub]
    ring

/-- Closed form of the zero-point energy: `E₀(r) = cot(π/(4r)) - 1` for `r ≥ 1`. -/
theorem zeroPoint_eq {r : ℕ} (hr : 1 ≤ r) : zeroPoint r = cot (π / (4 * r)) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hy0 : 0 < π / (4 * ((m : ℝ) + 1)) := by positivity
  have hyl : π / (4 * ((m : ℝ) + 1)) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hsy : 0 < sin (π / (4 * ((m : ℝ) + 1))) := sin_pos_of_pos_of_lt_pi hy0 hyl
  have hsum : zeroPoint (m + 1) =
      2 * ∑ i ∈ range m, sin (2 * ((i : ℝ) + 1) * (π / (4 * ((m : ℝ) + 1)))) := by
    rw [zeroPoint, sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [freq]
    push_cast
    congr 2
    field
  have hcos : cos ((2 * (m : ℝ) + 1) * (π / (4 * ((m : ℝ) + 1)))) =
      sin (π / (4 * ((m : ℝ) + 1))) := by
    rw [← cos_pi_div_two_sub]
    congr 1
    field
  have h := two_sin_mul_sum (π / (4 * ((m : ℝ) + 1))) m
  rw [hcos] at h
  push_cast
  rw [hsum, cot_eq_cos_div_sin, eq_sub_iff_add_eq, eq_div_iff hsy.ne']
  linear_combination h

/-! ## The zero-temperature force -/

/-- `d² (cot(π/(4(Rd + 1))) - cot(π/(4Rd)) - 4/π)`: by `zeroPoint_eq` this is
`d² (E₀(Rd + 1) - E₀(Rd) - 4/π)`, the zero-temperature force at physical separation `R` with `d`
links per unit length, after the bare tension has removed the linear divergence `4/π`. -/
def zeroTemp (R d : ℝ) : ℝ :=
  d ^ 2 * (cot (π / (4 * (R * d + 1))) - cot (π / (4 * (R * d))) - 4 / π)

/-- Explicit rate: `|zeroTemp R d - π/(12R²)| ≤ (π/12 + π³/32)/d` for `R, d ≥ 1`. -/
theorem abs_zeroTemp_sub_le {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) :
    |zeroTemp R d - π / (12 * R ^ 2)| ≤ (π / 12 + π ^ 3 / 32) / d := by
  have hpi := pi_pos
  have hR0 : 0 < R := by linarith
  have hd0 : 0 < d := by linarith
  have hRd : d ≤ R * d := by nlinarith
  have hr : 1 ≤ R * d := by nlinarith
  have hx0 : 0 < π / (4 * (R * d)) := by positivity
  have hx0' : π / (4 * (R * d)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [pi_le_four]
  have hx1 : 0 < π / (4 * (R * d + 1)) := by positivity
  have hx10 : π / (4 * (R * d + 1)) ≤ π / (4 * (R * d)) :=
    div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
  have b0 := abs_cot_sub_le hx0 hx0'
  have b1 := (abs_cot_sub_le hx1 (hx10.trans hx0')).trans (pow_le_pow_left₀ hx1.le hx10 3)
  have e : zeroTemp R d - π / (12 * R ^ 2) = -(π / (12 * R ^ 2 * (R * d + 1))) +
      (d ^ 2 * (cot (π / (4 * (R * d + 1))) -
          (1 / (π / (4 * (R * d + 1))) - π / (4 * (R * d + 1)) / 3)) -
        d ^ 2 * (cot (π / (4 * (R * d))) - (1 / (π / (4 * (R * d))) - π / (4 * (R * d)) / 3))) := by
    unfold zeroTemp
    field
  have hc : d ^ 2 * (π / (4 * (R * d))) ^ 3 ≤ π ^ 3 / 64 / d := by
    have e3 : d ^ 2 * (π / (4 * (R * d))) ^ 3 = π ^ 3 / 64 / d / R ^ 3 := by field
    rw [e3]
    exact div_le_self (by positivity) (one_le_pow₀ hR)
  have hfirst : π / (12 * R ^ 2 * (R * d + 1)) ≤ π / 12 / d := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hpi.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hR : (1:ℝ) ≤ R ^ 2)
      (by positivity : (0:ℝ) ≤ R * d + 1)]
  have hd2 : 0 ≤ d ^ 2 := by positivity
  have u1 := abs_le.mp b1
  have u0 := abs_le.mp b0
  have m1 := mul_le_mul_of_nonneg_left u1.2 hd2
  have m1' := mul_le_mul_of_nonneg_left u1.1 hd2
  have m0 := mul_le_mul_of_nonneg_left u0.2 hd2
  have m0' := mul_le_mul_of_nonneg_left u0.1 hd2
  have hpos : 0 ≤ π / (12 * R ^ 2 * (R * d + 1)) := by positivity
  have hpos' : 0 ≤ π / 12 / d := by positivity
  have esplit : (π / 12 + π ^ 3 / 32) / d = π / 12 / d + 2 * (π ^ 3 / 64 / d) := by ring
  rw [e, abs_le, esplit]
  constructor <;> linarith

/-- The zero-temperature force converges to the Lüscher value: `zeroTemp R d → π/(12R²)`. -/
theorem tendsto_zeroTemp {R : ℝ} (hR : 1 ≤ R) :
    Tendsto (fun d : ℕ => zeroTemp R d) atTop (𝓝 (π / (12 * R ^ 2))) := by
  apply tendsto_of_abs_sub_le (C := π / 12 + π ^ 3 / 32)
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact abs_zeroTemp_sub_le hR (by exact_mod_cast hd)

end
end Theory.GaussianString
