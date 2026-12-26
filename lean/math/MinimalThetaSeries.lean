import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Minimal theta functions I: the theta series and its Poisson form

For `τ = x + iy` with `y > 0` the lattice `ℤ + τℤ`, rescaled by `1/√y`, has covolume one. Its
theta function at `α = 1` is

  `Θ(τ) = ∑_{(m,n) ∈ ℤ²} exp(-π |m + nτ|² / y)`   (`theta`, and `thetaXY x y` in real coordinates).

This file proves, for `y > 0`:

* the series converges (`summable_theta`);
* its Poisson form (`thetaXY_eq`, `theta_eq`), obtained by summing over `m` with Mathlib's Gaussian
  Poisson summation formula (`Complex.tsum_exp_neg_quadratic`):

    `Θ(x + iy) = √y · ∑_{(n,k) ∈ ℤ²} exp(-π y (n² + k²)) cos(2π n k x)`;

* the lower bound `√y ≤ Θ(x + iy)` (`sqrt_le_thetaXY`), from the row `n = 0` of the series.

For `y ≤ 0` the family is not summable and `∑'` returns its junk value `0`; only the case `y > 0`
matters here and in the later files. Nothing in this file is specific to the hexagonal point. The
files `MinimalThetaModular`, `MinimalThetaSlope`, `MinimalThetaLine` and `MinimalTheta` build on it
to prove Montgomery's theorem at `α = 1` (H. L. Montgomery, *Minimal theta functions*, Glasgow
Math. J. 30 (1988) 75–85, proved for every `α > 0`): on the chamber `Im τ > 0`, `0 ≤ Re τ ≤ 1/2`,
`|τ| ≥ 1`, `Θ` is smallest exactly at the hexagonal point `1/2 + i√3/2`.
-/

namespace Theory.MinimalTheta
noncomputable section
set_option autoImplicit false

open Real

/-! ## The theta series -/

/-- The theta function at `α = 1` of the lattice `ℤ + τℤ` rescaled to covolume one:
`Θ(τ) = ∑_{(m,n) ∈ ℤ²} exp(-π |m + nτ|² / Im τ)`. It is meaningful for `Im τ > 0`; for
`Im τ ≤ 0` the family is not summable and the value is the junk value `0` of `∑'`. -/
def theta (τ : ℂ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-π * ‖(p.1 : ℂ) + p.2 * τ‖ ^ 2 / τ.im)

/-- The exponent `|m + n(x + iy)|² / y` of the theta series in real coordinates. -/
def quad (x y : ℝ) (p : ℤ × ℤ) : ℝ := (((p.1 : ℝ) + p.2 * x) ^ 2 + ((p.2 : ℝ) * y) ^ 2) / y

/-- The theta series in the real coordinates `τ = x + iy`. -/
def thetaXY (x y : ℝ) : ℝ := ∑' p : ℤ × ℤ, Real.exp (-π * quad x y p)

/-- The Poisson-dual series `∑_{(n,k) ∈ ℤ²} exp(-π y (n² + k²)) cos(2π n k x)`. -/
def dualSum (x y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
    Real.cos (2 * π * p.1 * p.2 * x)

theorem norm_sq_lattice (m n : ℤ) (τ : ℂ) :
    ‖(m : ℂ) + n * τ‖ ^ 2 = ((m : ℝ) + n * τ.re) ^ 2 + ((n : ℝ) * τ.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem theta_eq_thetaXY (τ : ℂ) : theta τ = thetaXY τ.re τ.im := by
  unfold theta thetaXY
  refine tsum_congr fun p => ?_
  rw [quad, ← norm_sq_lattice, mul_div_assoc]

/-! ## Convergence -/

/-- Gaussian sums over `ℤ` converge. -/
theorem summable_gauss {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-π * a * (n : ℝ) ^ 2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0).congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1
  ring

theorem summable_sq_gauss {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-π * a * (n : ℝ) ^ 2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 ha 2).congr fun n => ?_
  simp only [Int.cast_abs, sq_abs, mul_zero, zero_mul, sub_zero]
  congr 2
  ring

/-- Shifted Gaussian sums over `ℤ` converge. -/
theorem summable_shift (c : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun m : ℤ => Real.exp (-π * ((m : ℝ) + c) ^ 2 / y) := by
  have hu : 0 < y⁻¹ := inv_pos.mpr hy
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_)
    ((summable_gauss (half_pos hu)).mul_left (Real.exp (π * c ^ 2 / y)))
  rw [← Real.exp_add, Real.exp_le_exp]
  simp only [div_eq_mul_inv]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hu.le) (sq_nonneg ((m : ℝ) + 2 * c))]

theorem summable_gauss_prod {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℤ × ℤ =>
      Real.exp (-π * y * (p.1 : ℝ) ^ 2) * Real.exp (-π * y * (p.2 : ℝ) ^ 2) :=
  (summable_gauss hy).mul_of_nonneg (summable_gauss hy) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)

theorem exp_split (y : ℝ) (n k : ℤ) :
    Real.exp (-π * y * ((n : ℝ) ^ 2 + (k : ℝ) ^ 2)) =
      Real.exp (-π * y * (n : ℝ) ^ 2) * Real.exp (-π * y * (k : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem summable_exp_sq {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℤ × ℤ => Real.exp (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
  (summable_gauss_prod hy).congr fun p => (exp_split y p.1 p.2).symm

/-- The dual series converges for `y > 0`. -/
theorem summable_dual (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℤ × ℤ => Real.exp (-π * y * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
      Real.cos (2 * π * p.1 * p.2 * x) := by
  refine Summable.of_norm_bounded (summable_exp_sq hy) fun p => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-! ## Poisson summation in one variable -/

theorem exp_re_aux (a b : ℝ) :
    (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)).re = Real.exp a * Real.cos b := by
  rw [Complex.exp_re]
  simp

theorem norm_exp_aux (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp

set_option maxHeartbeats 1000000 in
/-- **Gaussian Poisson summation with a shift**: for `y > 0`,
`∑_m exp(-π (m + c)² / y) = √y ∑_k exp(-π y k²) cos(2π k c)`. -/
theorem poisson_shift (c : ℝ) {y : ℝ} (hy : 0 < y) :
    ∑' m : ℤ, Real.exp (-π * ((m : ℝ) + c) ^ 2 / y) =
      √y * ∑' k : ℤ, Real.exp (-π * y * (k : ℝ) ^ 2) * Real.cos (2 * π * k * c) := by
  have ha : 0 < (y : ℂ).re := by rw [Complex.ofReal_re]; exact hy
  have hI : Complex.I * (-Complex.I * (c : ℂ)) = c := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have e1 : ∀ n : ℤ, Complex.exp (-(π : ℂ) / (y : ℂ) *
      ((n : ℂ) + Complex.I * (-Complex.I * (c : ℂ))) ^ 2) =
        ((Real.exp (-π * ((n : ℝ) + c) ^ 2 / y) : ℝ) : ℂ) := by
    intro n
    rw [hI, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have e2 : ∀ n : ℤ, -(π : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * (-Complex.I * (c : ℂ)) * n =
      ((-π * y * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((-(2 * π * n * c) : ℝ) : ℂ) * Complex.I := by
    intro n
    push_cast
    ring
  have hc : (y : ℂ) ^ (1 / 2 : ℂ) = ((√y : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
    norm_num
  have hsq : ((√y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  have hs : Summable fun n : ℤ =>
      Complex.exp (-(π : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * (-Complex.I * (c : ℂ)) * n) :=
    Summable.of_norm_bounded (summable_gauss hy) fun n => le_of_eq (by rw [e2, norm_exp_aux])
  have key := Complex.tsum_exp_neg_quadratic ha (-Complex.I * c)
  rw [tsum_congr e1, ← Complex.ofReal_tsum, hc] at key
  have key2 : ((∑' m : ℤ, Real.exp (-π * ((m : ℝ) + c) ^ 2 / y) : ℝ) : ℂ) =
      ((√y : ℝ) : ℂ) * ∑' n : ℤ, Complex.exp (-(π : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
        2 * (π : ℂ) * (-Complex.I * (c : ℂ)) * n) := by
    rw [key, ← mul_assoc, mul_one_div_cancel hsq, one_mul]
  have hre := congrArg Complex.re key2
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_tsum hs] at hre
  rw [hre]
  congr 1
  exact tsum_congr fun n => by rw [e2, exp_re_aux, Real.cos_neg]

/-! ## The Poisson form of the theta series -/

theorem quad_split (x : ℝ) {y : ℝ} (hy : 0 < y) (p : ℤ × ℤ) :
    Real.exp (-π * quad x y p) =
      Real.exp (-π * ((p.1 : ℝ) + p.2 * x) ^ 2 / y) * Real.exp (-π * y * (p.2 : ℝ) ^ 2) := by
  have h : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  rw [quad, ← Real.exp_add]
  congr 1
  linear_combination (-π * (p.2 : ℝ) ^ 2 * y) * h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- One row of the theta series, summed over `m` by Poisson summation. -/
theorem row_eq (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    ∑' m : ℤ, Real.exp (-π * ((m : ℝ) + n * x) ^ 2 / y) * Real.exp (-π * y * (n : ℝ) ^ 2) =
      √y * ∑' k : ℤ, Real.exp (-π * y * ((n : ℝ) ^ 2 + (k : ℝ) ^ 2)) *
        Real.cos (2 * π * n * k * x) := by
  rw [tsum_mul_right, poisson_shift _ hy, mul_assoc, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun k => ?_
  rw [exp_split, show 2 * π * (k : ℝ) * ((n : ℝ) * x) = 2 * π * n * k * x by ring]
  ring

theorem summable_rows (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun q : ℤ × ℤ => Real.exp (-π * ((q.2 : ℝ) + q.1 * x) ^ 2 / y) *
      Real.exp (-π * y * (q.1 : ℝ) ^ 2) := by
  refine (summable_prod_of_nonneg fun q => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).mpr
    ⟨fun n => (summable_shift ((n : ℝ) * x) hy).mul_right (Real.exp (-π * y * (n : ℝ) ^ 2)), ?_⟩
  refine (((summable_dual x hy).prod).mul_left √y).congr fun n => ?_
  exact (row_eq x hy n).symm

/-- The theta series converges for `y > 0`. -/
theorem summable_theta (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℤ × ℤ => Real.exp (-π * quad x y p) := by
  rw [← (Equiv.prodComm ℤ ℤ).summable_iff]
  exact (summable_rows x hy).congr fun q => (quad_split x hy ((Equiv.prodComm ℤ ℤ) q)).symm

/-- **Poisson form of the theta series** (real coordinates): for `y > 0`,
`Θ(x + iy) = √y ∑_{(n,k) ∈ ℤ²} exp(-π y (n² + k²)) cos(2π n k x)`. -/
theorem thetaXY_eq (x : ℝ) {y : ℝ} (hy : 0 < y) : thetaXY x y = √y * dualSum x y := by
  have h1 : thetaXY x y = ∑' q : ℤ × ℤ, Real.exp (-π * ((q.2 : ℝ) + q.1 * x) ^ 2 / y) *
      Real.exp (-π * y * (q.1 : ℝ) ^ 2) := by
    rw [thetaXY, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
    exact tsum_congr fun q => quad_split x hy ((Equiv.prodComm ℤ ℤ) q)
  rw [h1, (summable_rows x hy).tsum_prod, dualSum, (summable_dual x hy).tsum_prod,
    ← tsum_mul_left]
  exact tsum_congr fun n => row_eq x hy n

/-- **Poisson form of the theta function**: for `Im τ > 0`,
`Θ(τ) = √(Im τ) ∑_{(n,k) ∈ ℤ²} exp(-π Im τ (n² + k²)) cos(2π n k Re τ)`. -/
theorem theta_eq {τ : ℂ} (hτ : 0 < τ.im) : theta τ = √τ.im * dualSum τ.re τ.im := by
  rw [theta_eq_thetaXY, thetaXY_eq _ hτ]

/-! ## A lower bound from the row `n = 0` -/

theorem quad_row (x y : ℝ) (m : ℤ) : -π * quad x y (m, 0) = -π * ((m : ℝ) + 0) ^ 2 / y := by
  simp only [quad, Int.cast_zero, zero_mul, add_zero]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- `√y ≤ Θ(x + iy)`: the terms with `n = 0` alone sum to `√y ∑_k exp(-π y k²) ≥ √y`. -/
theorem sqrt_le_thetaXY (x : ℝ) {y : ℝ} (hy : 0 < y) : √y ≤ thetaXY x y := by
  have hrow : ∑' m : ℤ, Real.exp (-π * ((m : ℝ) + 0) ^ 2 / y) ≤ thetaXY x y := by
    refine Summable.tsum_le_tsum_of_inj (fun m : ℤ => ((m, 0) : ℤ × ℤ))
      (fun a b h => (Prod.ext_iff.mp h).1) (fun c _ => (Real.exp_pos _).le)
      (fun m => le_of_eq ?_) (summable_shift 0 hy) (summable_theta x hy)
    show Real.exp (-π * ((m : ℝ) + 0) ^ 2 / y) = Real.exp (-π * quad x y (m, 0))
    rw [quad_row]
  have hk : 1 ≤ ∑' k : ℤ, Real.exp (-π * y * (k : ℝ) ^ 2) * Real.cos (2 * π * k * 0) := by
    have hs : Summable fun k : ℤ => Real.exp (-π * y * (k : ℝ) ^ 2) * Real.cos (2 * π * k * 0) := by
      simp only [mul_zero, Real.cos_zero, mul_one]
      exact summable_gauss hy
    have h0 := hs.le_tsum 0 fun j _ => by
      simp only [mul_zero, Real.cos_zero, mul_one]
      exact (Real.exp_pos _).le
    simpa using h0
  rw [poisson_shift 0 hy] at hrow
  calc √y = √y * 1 := (mul_one _).symm
    _ ≤ √y * ∑' k : ℤ, Real.exp (-π * y * (k : ℝ) ^ 2) * Real.cos (2 * π * k * 0) :=
        mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)
    _ ≤ thetaXY x y := hrow

end
end Theory.MinimalTheta
