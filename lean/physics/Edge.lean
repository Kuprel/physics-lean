import physics.Scales
import math.Edge

/-! # Numerical crossing and horizon examples with the specified inputs -/
namespace Theory.Edge
open Real Scales

/-- **The smallest length is about `2.3e-35` metres.** Stated with squares so that no square
root is needed: `2 G ħ / c³` lies between `(2.2e-35)²` and `(2.3e-35)²`. -/
theorem smallest_length_value :
    (2.2e-35 : ℝ) ^ 2 < 2 * (G_SI * hbar_SI / c_SI ^ 3) ∧
      2 * (G_SI * hbar_SI / c_SI ^ 3) < (2.3e-35 : ℝ) ^ 2 := by
  apply scale_interval two_pos planck_length_value <;> norm_num

/-- **The crossing mass is about 15 micrograms.** Stated with squares: `ħ c / (2 G)` lies
between `(1.5e-8 kg)²` and `(1.6e-8 kg)²`. -/
theorem crossing_mass_value :
    (1.5e-8 : ℝ) ^ 2 < hbar_SI * c_SI / (2 * G_SI) ∧
      hbar_SI * c_SI / (2 * G_SI) < (1.6e-8 : ℝ) ^ 2 := by
  refine ⟨lt_of_le_of_lt ?_ central_intervals.2.2.1, lt_of_lt_of_le central_intervals.2.2.2 ?_⟩ <;>
    norm_num [G_SI, c_SI]

/-- **About `5 × 10¹²²` bits.** Take a sphere of radius `R = 1.7e26` metres.
If the count bound applies, its area `4 π R²` gives a maximum of
`A / (4 ℓ_P² ln 2) = π R² / (ℓ_P² ln 2)` bits. That number lies between `4.9e122` and
`5.1e122`. -/
theorem universe_qubits :
    (4.9e122 : ℝ) < π * radiusSI ^ 2 / (G_SI * hbar_SI / c_SI ^ 3 * Real.log 2) ∧
      π * radiusSI ^ 2 / (G_SI * hbar_SI / c_SI ^ 3 * Real.log 2) < (5.1e122 : ℝ) := by
  apply sphere_interval (sq_nonneg _) planck_length_value <;> norm_num [radiusSI]

end Theory.Edge
