import math.SelfDualCorner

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

abbrev Gradient := ℂ →L[ℝ] ℝ

def size (L : Gradient) := Real.sqrt ((L 1)^2 + (L Complex.I)^2)

theorem components (L : Gradient) (z : ℂ) : L z = z.re * L 1 + z.im * L Complex.I := by
  have h : z.re • (1:ℂ) + z.im • Complex.I = z := by apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [← h,map_add,map_smul,map_smul]
  rfl

theorem size_pos {L : Gradient} (h : L ≠ 0) : 0 < size L := by
  apply Real.sqrt_pos_of_pos
  by_contra! e
  have a : L 1 = 0 := by nlinarith [sq_nonneg (L Complex.I)]
  have b : L Complex.I = 0 := by nlinarith [sq_nonneg (L 1)]
  apply h
  apply ContinuousLinearMap.ext
  intro z
  rw [components,a,b]
  simp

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

theorem three {x y z r : ℝ} (s : x+y+z = 0)
    (t : x^2+y^2+z^2 = 3/2 * r^2) :
    x ≤ -r/2 ∨ y ≤ -r/2 ∨ z ≤ -r/2 := by
  by_contra! h
  have a : 0 < x+r/2 := by linarith [h.1]
  have b : 0 < y+r/2 := by linarith [h.2.1]
  have c : 0 < z+r/2 := by linarith [h.2.2]
  have d : 0 = (x+r/2)*(y+r/2) + (x+r/2)*(z+r/2) + (y+r/2)*(z+r/2) := by
    linear_combination (1/2:ℝ) * t - ((x+y+z)/2+r) * s
  exact (add_pos (add_pos (mul_pos a b) (mul_pos a c)) (mul_pos b c)).ne d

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
