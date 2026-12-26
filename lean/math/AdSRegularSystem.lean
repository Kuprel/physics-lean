import Mathlib
import math.Irreducible

/-!
# The spherical Einstein–scalar system of U32 in the regular variable y = sin² x

`UnsolvedTargets.AdSDynamics.Evolution` writes the spherically symmetric Einstein equations with a
real massless scalar in five spacetime dimensions in the compact radial coordinate `x`. The
coefficients of that system are singular at the centre `x = 0` and at the boundary `x = π/2`.

Put `y = sin² x`, and divide the scalar and its velocity by `cos⁴ x`: the scalar is
`cos⁴ x · Ψ(t, y)` and the velocity is `cos⁴ x · X(t, y)`. Every coefficient of the resulting
system is a polynomial in `y`, and the two singular points become the ordinary points `y = 0` and
`y = 1`. This file only states that regular system, on a box `|t| < τ`, `|y| < r`. It proves
nothing. The passage back to the coordinate `x` and the existence of solutions are in other
modules.
-/
namespace Theory.AdSRegular
noncomputable section
set_option autoImplicit false
open Set

/-- A field as a function of time `t` and of `y = sin² x`. -/
abbrev Field := ℝ × ℝ → ℝ

/-- The time derivative at fixed `y`. -/
def dt (f : Field) (t y : ℝ) : ℝ := deriv (fun u => f (u, y)) t

/-- The derivative in `y` at fixed time. -/
def dy (f : Field) (t y : ℝ) : ℝ := deriv (fun v => f (t, v)) y

/-- The four fields. The scalar is `cos⁴ x · Ψ` and its velocity is `cos⁴ x · X`. The metric
functions `A` and `δ` are those of the target, read as functions of `y`. -/
structure Fields where
  Ψ : Field
  X : Field
  A : Field
  δ : Field

namespace Fields
variable (F : Fields)

/-- The radial derivative of the scalar is `2 sin x cos³ x · g`. -/
def g : Field := fun z => (1 - z.2) * dy F.Ψ z.1 z.2 - 2 * F.Ψ z

/-- The energy density `(∂ₓφ)² + Π²` of the target, as a function of `y`. -/
def energy : Field := fun z => (1 - z.2) ^ 3 * (4 * z.2 * F.g z ^ 2 + (1 - z.2) * F.X z ^ 2)

/-- The coordinate speed of light `A e^{-δ}`. -/
def speed : Field := fun z => F.A z * Real.exp (-F.δ z)

/-- The product of the speed and `g`. -/
def flux : Field := fun z => F.speed z * F.g z

/-- The open box `|t| < τ`, `|y| < r`. -/
def box (τ r : ℝ) : Set (ℝ × ℝ) := Ioo (-τ) τ ×ˢ Ioo (-r) r

/-- The regular system. The fields are smooth on the box. The evolution and constraint equations
are required for `0 < y < 1`, which is `0 < x < π/2`. -/
structure Solves (τ r : ℝ) : Prop where
  smooth : ∀ f ∈ [F.Ψ, F.X, F.A, F.δ], ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)
  centre : ∀ t ∈ Ioo (-τ) τ, F.δ (t, 0) = 0 ∧ F.A (t, 0) = 1 ∧ F.A (t, 1) = 1
  positive : ∀ t ∈ Ioo (-τ) τ, ∀ y ∈ Icc (0 : ℝ) 1, 0 < F.A (t, y)
  evolve : ∀ t ∈ Ioo (-τ) τ, ∀ y ∈ Ioo (0 : ℝ) 1,
    dt F.Ψ t y = F.speed (t, y) * F.X (t, y) ∧
    dt F.X t y = 8 * F.flux (t, y) + 4 * y * dy F.flux t y ∧
    y * (1 - y) * dy F.A t y =
      (1 + y) * (1 - F.A (t, y)) - y * (1 - y) * F.A (t, y) * F.energy (t, y) / 2 ∧
    dy F.δ t y = -F.energy (t, y) / 2

end Fields
end
end Theory.AdSRegular
