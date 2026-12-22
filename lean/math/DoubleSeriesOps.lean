import math.DoubleSeries

/-!
# Operators on formal series in two variables

Definitions only: constants, the two integral operators in `y` that occur in the regular form of
the Einstein–scalar system, and the exponential of a series without constant term in `y`. Each
acts on the coefficients of `tᵐ` one at a time. This file proves nothing.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

/-- A constant, as a formal series. -/
def const (c : ℝ) : Formal := PowerSeries.C (PowerSeries.C c)

/-- The primitive in `y` that vanishes at `y = 0`: the formal `∫₀^y U dη`. -/
def J1 (U : Formal) : Formal :=
  PowerSeries.mk fun m => PowerSeries.mk fun n =>
    if n = 0 then 0 else coeff₂ U m (n - 1) / (n : ℝ)

/-- The formal `y⁻² ∫₀^y η U(η) dη`: it divides the coefficient of `yⁿ` by `n + 2`. -/
def J2 (U : Formal) : Formal :=
  PowerSeries.mk fun m => PowerSeries.mk fun n => coeff₂ U m n / ((n : ℝ) + 2)

/-- The exponential series `∑ₖ Uᵏ/k!`, meant for `U` without constant term in `y`. Then `Uᵏ` has no
term below `yᵏ`, so the coefficient of `yⁿ` only needs the powers `k ≤ n`. -/
def exp (U : Formal) : Formal :=
  PowerSeries.mk fun m => PowerSeries.mk fun n =>
    coeff₂ (∑ k ∈ Finset.range (n + 1), const ((k.factorial : ℝ)⁻¹) * U ^ k) m n

end
end Theory.DoubleSeries
