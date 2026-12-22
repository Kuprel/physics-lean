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

end
end Theory.SelfDualCorner
