import math.BMNDiagramProducts

/-!
# Expansion of both sets of boundary terms
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open BES

variable {r : ℝ}

theorem first_cubic (h : 0 ≤ r) :
    Cubic (fun e => firstEdge (edges r e) e)
      ((r+4)/((r+2)*(r+3))) ((r^2+2*r-4)/((r+2)*(r+3))) ((r^2+2*r+2)/(r+3))
      ((r^4+6*r^3+14*r^2+18*r+12-(2*r^3+28*r^2+94*r+88)*zetaSum 3)/((r+2)*(r+3))) := by
  refine Cubic.change (f := edgeK r) ?_ (first_eq h).symm
  apply ((((slope 2 6).times (pair₁_cubic h)).plus
    ((affine (-1) 3).times (pair₂_cubic h))).plus
      ((slope ((r+6)/2) ((r^2+13*r+26)/2)).times (pair₃_cubic h))).coeffs
  all_goals field_simp; ring

theorem second_cubic (h : 0 ≤ r) :
    Cubic (fun e => secondEdge (edges r e) e (1+r*e))
      (1/(r+2)) (-(3*r+8)/((r+2)*(r+3))) (-2)
      (-((4*r^3+32*r^2+82*r+66)*zetaSum 3+2*r^3+19*r^2+58*r+56)/((r+2)*(r+3))) := by
  refine Cubic.change (f := edgeL r) ?_ (second_eq h).symm
  apply ((((slope 1 (2*r+7)).times (pair₁_cubic h)).plus
    ((slope ((r+3)/(r+1)) ((7*r+13)/(r+1))).times (pair₂_cubic h))).plus
      ((affine (-1/(r+1)) ((r+3)/(r+1))).times (pair₃_cubic h))).coeffs
  all_goals field_simp; ring

end
end Theory.PlaneWave.Diagram
