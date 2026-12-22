import math.CornerSlope
import physics.SelfDualCorner

/-!
# Three rotated first variations

The smallest among three rotated copies of a nonzero real linear form
is at most minus half the product of gradient length and radius. The
coefficient 1/2 is attained. This will allow a nondifferentiable
lowest dimension even when the individual branches are smooth.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges
open scoped ComplexConjugate

theorem linear_sum (L : Gradient) (z : ℂ) :
    L z + L (rotate z) + L (rotate (rotate z)) = 0 := by
  rw [← map_add,← map_add,sum_zero,map_zero]

theorem linear_squares (L : Gradient) (z : ℂ) :
    (L z)^2 + (L (rotate z))^2 + (L (rotate (rotate z)))^2 =
      3/2 * (size L * ‖z‖)^2 := by
  have e : L (rotate (rotate z)) = -(L z + L (rotate z)) := by
    linarith only [linear_sum L z]
  rw [e,components L z,components L (rotate z),mul_pow,size,Real.sq_sqrt (by positivity),
    Complex.sq_norm,Complex.normSq_apply]
  simp only [rotate,neg_mul,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,corner]
  linear_combination
    (2 * (z.im * L 1 - z.re * L Complex.I)^2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem least_slope (L : Gradient) (z : ℂ) :
    L z ≤ -(size L * ‖z‖)/2 ∨ L (rotate z) ≤ -(size L * ‖z‖)/2 ∨
      L (rotate (rotate z)) ≤ -(size L * ‖z‖)/2 :=
  three (linear_sum L z) (linear_squares L z)

theorem sharp :
    min (1:ℂ).re (min (rotate 1).re (rotate (rotate 1)).re) = -(1:ℝ)/2 := by
  have e : rotate (rotate 1) = corner-1 := by
    unfold rotate
    rw [mul_one,neg_mul_neg,← sq,corner_sq]
  rw [e]
  norm_num [rotate,corner]

end
end Theory.SelfDualCorner
