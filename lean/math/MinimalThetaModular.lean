import math.MinimalThetaSeries

/-!
# Minimal theta functions II: modular invariance

The theta function `Θ(x + iy) = thetaXY x y` of `MinimalThetaSeries` is a sum over the lattice
`ℤ²`, and the generators of the modular group act on it by permuting the lattice points. This file
proves, by reindexing the sum along explicit bijections of `ℤ²`:

* `thetaXY_add_one`: `Θ(τ + 1) = Θ(τ)`;
* `thetaXY_neg`: `Θ(-x + iy) = Θ(x + iy)`;
* `thetaXY_S`: `Θ(-1/τ) = Θ(τ)` for `Im τ > 0`, written in real coordinates;
* `thetaXY_one_sub`: `Θ((1 - x) + iy) = Θ(x + iy)`;
* `thetaXY_orbit`: `Θ(x_y + i h(y)) = Θ(1/2 + iy)` with `h(y) = y / (1/4 + y²)` and
  `x_y = (1/2) / (1/4 + y²)`; this is the image of `1/2 + iy` under `τ ↦ -1/(τ - 1)`.

The identities are exact. `thetaXY_S` and `thetaXY_orbit` assume `y > 0`, used only to clear
denominators; the other identities need no hypothesis.
-/

namespace Theory.MinimalTheta
noncomputable section
set_option autoImplicit false

open Real

/-- Reindexing the lattice sum along a bijection of `ℤ²` that matches the exponents. -/
theorem thetaXY_eq_of_bij {x y x' y' : ℝ} (f g : ℤ × ℤ → ℤ × ℤ) (hgf : ∀ p, g (f p) = p)
    (hfg : ∀ p, f (g p) = p) (h : ∀ p, quad x' y' (f p) = quad x y p) :
    thetaXY x' y' = thetaXY x y := by
  have key := (Equiv.mk f g hgf hfg).tsum_eq fun p => Real.exp (-π * quad x' y' p)
  simp only [Equiv.coe_fn_mk, h] at key
  exact key.symm

/-- `Θ(τ + 1) = Θ(τ)`. -/
theorem thetaXY_add_one (x y : ℝ) : thetaXY (x + 1) y = thetaXY x y := by
  refine thetaXY_eq_of_bij (fun p => (p.1 - p.2, p.2)) (fun p => (p.1 + p.2, p.2))
    (fun p => by simp) (fun p => by simp) fun p => ?_
  simp only [quad]
  push_cast
  ring

/-- `Θ(-x + iy) = Θ(x + iy)`. -/
theorem thetaXY_neg (x y : ℝ) : thetaXY (-x) y = thetaXY x y := by
  refine thetaXY_eq_of_bij (fun p => (p.1, -p.2)) (fun p => (p.1, -p.2))
    (fun p => by simp) (fun p => by simp) fun p => ?_
  simp only [quad]
  push_cast
  ring

/-- `Θ(-1/τ) = Θ(τ)` in real coordinates: `-1/(x + iy) = (-x + iy)/(x² + y²)`. -/
theorem thetaXY_S (x : ℝ) {y : ℝ} (hy : 0 < y) :
    thetaXY (-x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) = thetaXY x y := by
  have hS : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hs : (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hS
  refine thetaXY_eq_of_bij (fun p => (p.2, -p.1)) (fun p => (-p.2, p.1))
    (fun p => by simp) (fun p => by simp) fun p => ?_
  simp only [quad, div_div_eq_mul_div]
  push_cast
  linear_combination (y⁻¹ * (2 * (p.2 : ℝ) * p.1 * x +
    (p.1 : ℝ) ^ 2 * ((x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2)⁻¹ + 1))) * hs

/-- `Θ((1 - x) + iy) = Θ(x + iy)`. -/
theorem thetaXY_one_sub (x y : ℝ) : thetaXY (1 - x) y = thetaXY x y := by
  rw [show 1 - x = -x + 1 by ring, thetaXY_add_one, thetaXY_neg]

/-- The modular image of `1/2 + iy` under `τ ↦ -1/(τ - 1)` is
`(1/2)/(1/4 + y²) + i y/(1/4 + y²)`, so `Θ` takes the same value there. -/
theorem thetaXY_orbit {y : ℝ} (hy : 0 < y) :
    thetaXY (1 / 2 / (1 / 4 + y ^ 2)) (y / (1 / 4 + y ^ 2)) = thetaXY (1 / 2) y := by
  have e1 : (1 / 2 : ℝ) / (1 / 4 + y ^ 2) = -(-(1 / 2)) / ((-(1 / 2)) ^ 2 + y ^ 2) := by
    norm_num
  have e2 : y / (1 / 4 + y ^ 2) = y / ((-(1 / 2) : ℝ) ^ 2 + y ^ 2) := by norm_num
  rw [e1, e2, thetaXY_S _ hy, thetaXY_neg]

end
end Theory.MinimalTheta
