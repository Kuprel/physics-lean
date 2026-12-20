import math.BMNDiagramEdges

/-!
# Coefficients for the contracted bubble pairs at any nonnegative shift
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open BES

theorem affine (a b : ℝ) : Cubic (fun e => a+b*e) a b 0 0 := by
  apply ((Cubic.const a).plus (Cubic.variable_eq.scale b)).coeffs <;> ring

theorem slope (a b : ℝ) : Cubic (fun e => a-b*e) a (-b) 0 0 := by
  apply ((Cubic.const a).minus (Cubic.variable_eq.scale b)).coeffs <;> ring

theorem bubble01 :
    Cubic (bubble 0 1) (1/2) (1/2) (3/2) (9/2-3*zetaSum 3) := by
  apply (bubble_cubic 0 1 (by norm_num)).coeffs
  all_goals try unfold coeff
  all_goals ring

theorem bubble11 :
    Cubic (bubble 1 1) (1/3) (2/3) (8/3) (32/3-22/3*zetaSum 3) := by
  apply (bubble_cubic 1 1 (by norm_num)).coeffs
  all_goals try unfold coeff
  all_goals ring

variable {r : ℝ}

theorem pair₁_cubic (h : 0 ≤ r) :
    Cubic (pair₁ r) (1/(2*(r+3))) (1/2) ((r^2+7*r+13)/(2*(r+3)))
      ((r+5-2*zetaSum 3)*(r^2+6*r+11)/(2*(r+3))) := by
  apply (bubble01.times (bubble_cubic 0 (r+2) (by positivity))).coeffs
  all_goals try unfold coeff
  all_goals field_simp; ring

theorem pair₂_cubic (h : 0 ≤ r) :
    Cubic (pair₂ r) (1/(2*(r+3))) (1/2) ((r^2+7*r+13)/(2*(r+3)))
      ((r^3+11*r^2+41*r+55-(6*r^2+24*r+22)*zetaSum 3)/(2*(r+3))) := by
  apply (bubble01.times (bubble_cubic 2 r (by positivity))).coeffs
  all_goals try unfold coeff
  all_goals field_simp; ring

theorem pair₃_cubic (h : 0 ≤ r) :
    Cubic (pair₃ r) (1/((r+2)*(r+3))) ((2*r+3)/((r+2)*(r+3)))
      ((3*r^2+13*r+13)/((r+2)*(r+3)))
      ((4*r^3+30*r^2+72*r+55-(6*r^2+24*r+22)*zetaSum 3)/((r+2)*(r+3))) := by
  apply ((bubble_cubic 0 (r+2) (by positivity)).times (bubble_cubic 1 r (by positivity))).coeffs
  all_goals try unfold coeff
  all_goals field_simp; ring

end
end Theory.PlaneWave.Diagram
