import Mathlib
import math.Irreducible

/-!
# Formal power series in two variables and their sums

A formal series `∑ uₘₙ tᵐ yⁿ` is stored as a power series in `t` whose coefficients are power
series in `y`. Sums and products are then those of a commutative ring. This file fixes the
definitions shared by the modules that use such series: the coefficients, the two formal
derivatives, the sum of the series at a point, and convergence on an open box. It proves nothing.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

/-- Formal series `∑ uₘₙ tᵐ yⁿ`. The outer variable is `t` and the inner variable is `y`. -/
abbrev Formal := PowerSeries (PowerSeries ℝ)

/-- The coefficient of `tᵐ yⁿ`. -/
def coeff₂ (U : Formal) (m n : ℕ) : ℝ := PowerSeries.coeff n (PowerSeries.coeff m U)

/-- The series `t`. -/
def T : Formal := PowerSeries.X

/-- The series `y`. -/
def Y : Formal := PowerSeries.C PowerSeries.X

/-- The formal derivative in `t`. -/
def dt (U : Formal) : Formal := PowerSeries.derivative (R := (PowerSeries ℝ)) U

/-- The formal derivative in `y`, taken in each coefficient of `tᵐ`. -/
def dy (U : Formal) : Formal :=
  PowerSeries.mk fun m => PowerSeries.derivative (R := ℝ) (PowerSeries.coeff m U)

/-- The sum of the series at the point `(t, y)`. It is zero if the terms are not summable. -/
def eval (U : Formal) (z : ℝ × ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, coeff₂ U p.1 p.2 * z.1 ^ p.1 * z.2 ^ p.2

/-- Convergence on the open box `|t| < τ`, `|y| < r`: for all smaller radii the terms are
bounded. -/
def Converges (U : Formal) (τ r : ℝ) : Prop :=
  ∀ τ' r' : ℝ, 0 ≤ τ' → τ' < τ → 0 ≤ r' → r' < r →
    ∃ C : ℝ, ∀ m n : ℕ, |coeff₂ U m n| * τ' ^ m * r' ^ n ≤ C

end
end Theory.DoubleSeries
