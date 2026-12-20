import math.ThermalProducts

/-!
# Exchanging the two thermal cycles

The antiperiodic trace is invariant. Exchanging a parity insertion
with integer modes introduces the factor √2 per chiral sector.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real ModularSpectrum

variable {b : ℝ}

theorem dual_dual (b : ℝ) : dual (dual b) = b := by
  rw [dual,dual,div_div_cancel₀ (by positivity : 4 * π^2 ≠ 0)]

theorem half (b : ℝ) : dual b / 2 = dual (2*b) := by
  unfold dual
  ring

theorem twice (b : ℝ) : 2 * dual b = dual (b/2) := by
  unfold dual
  ring

theorem exchange_twisted (hb : 0 < b) :
    twisted (dual b) = √2 * periodic b := by
  apply mul_right_cancel₀ (positive (dual_pos hb)).ne'
  have s : √(2*b/(2*π)) = √2 * √(b/(2*π)) := by
    rw [mul_div_assoc,Real.sqrt_mul (by positivity)]
  rw [twisted_formula (dual_pos hb),half,exchange (by positivity : 0 < 2*b),
    exchange hb,s,mul_mul_mul_comm (√2) (periodic b),periodic_formula hb]

theorem exchange_periodic (hb : 0 < b) :
    √2 * periodic (dual b) = twisted b := by
  rw [← exchange_twisted (dual_pos hb),dual_dual b]

theorem exchange_ns (hb : 0 < b) : ns (dual b) = ns b := by
  have a := positive (half_pos (dual_pos hb))
  have u := positive (by have := dual_pos hb; positivity : 0 < 2 * dual b)
  have e : √(2*b/(2*π)) * √(b/2/(2*π)) = (√(b/(2*π)))^2 := by
    rw [← Real.sqrt_mul (by positivity),Real.sq_sqrt (by positivity),
      show 2*b/(2*π) * (b/2/(2*π)) = (b/(2*π))^2 by ring,Real.sqrt_sq (by positivity)]
  apply mul_right_cancel₀ (mul_pos a u).ne'
  rw [ns_formula (dual_pos hb),half,twice,exchange hb,exchange (by positivity : 0 < 2*b),
    exchange (half_pos hb),mul_pow,mul_mul_mul_comm (√(2*b/(2*π))),e,
    mul_comm (dedekind (2*b)),mul_left_comm,ns_formula hb]

end
end Theory.ThermalCircle
