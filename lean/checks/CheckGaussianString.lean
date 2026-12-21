import math.GaussianString

/-!
# Checks for the free Gaussian string witness of `confiningStringForce`

The free (Gaussian) lattice string with two transverse components, bare tension
`σ/d² - 4/π` and all excited states kept satisfies the target `confiningStringForce` (U27),
with static force exactly `σ + π/(12 R²)`. At fixed time extent `T` the continuum force still
contains the positive excited-state term `thermalLimit R T`; it vanishes only as `T → ∞`.
This is a satisfiability witness for the target. It says nothing about SU(3) Yang–Mills theory.
-/
open Theory.GaussianString
open Filter Topology Real

-- The lowest mode of a two-link string: `ω(2, 1) = 2 sin(π/4) = √2`.
example : freq 2 1 = √2 := by
  unfold freq
  push_cast
  rw [show π * 1 / (2 * 2) = π / 4 by ring, sin_pi_div_four]
  ring

-- Zero-point energy in closed form.
example (r : ℕ) (hr : 1 ≤ r) : zeroPoint r = cot (π / (4 * r)) - 1 := zeroPoint_eq hr

-- The zero-temperature force tends to the Lüscher value `π/(12 R²)`.
example (R : ℝ) (hR : 1 ≤ R) :
    Tendsto (fun d : ℕ => zeroTemp R d) atTop (𝓝 (π / (12 * R ^ 2))) :=
  tendsto_zeroTemp hR

-- The excited states: continuum limit at fixed `T`, positive, and gone as `T → ∞`.
example (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * thermalDiff R T d) atTop (𝓝 (thermalLimit R T)) :=
  tendsto_thermalDiff hR hT

example (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) : 0 < thermalLimit R T := thermalLimit_pos hR hT

example (R : ℕ) (hR : 1 ≤ R) : Tendsto (fun T : ℕ => thermalLimit R T) atTop (𝓝 0) :=
  tendsto_thermalLimit hR

-- The force of the model at fixed `T`, in the continuum limit.
example (σ : ℝ) (R T v : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Tendsto (fun k => (gaussianLoops σ).force R T v k) atTop
      (𝓝 (σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T)) :=
  tendsto_force σ hR hT v

-- The static force is exactly `σ + π/(12 R²)`, for every real `σ`.
example (σ : ℝ) (R : ℕ) (hR : 0 < R) (z : ℝ) :
    (gaussianLoops σ).staticForce R z ↔ z = σ + π / (12 * (R : ℝ) ^ 2) :=
  staticForce_iff σ hR z

-- The target holds, here with `σ = 1`.
example : UnsolvedTargets.confiningStringForce (fun _ : Unit => gaussianLoops 1) :=
  confiningStringForce_gaussian one_pos

#print axioms zeroPoint_eq
#print axioms tendsto_zeroTemp
#print axioms tendsto_thermalDiff
#print axioms thermalLimit_pos
#print axioms tendsto_thermalLimit
#print axioms tendsto_force
#print axioms staticForce_iff
#print axioms confiningStringForce_gaussian
