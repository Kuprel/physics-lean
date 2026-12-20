import math.BMNDiagramProducts

/-!
# The triangle rule when the central propagator has unit power
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology BES

/-- The two instances r=1 and r=2 are equation A.4 of
arXiv:0705.0321, in units of two one-loop bubbles. -/
def triangle (r e : ℝ) :=
  (moved 0 r e - moved 0 (r+1) e + r*e*(bubble 0 r e - bubble 1 r e)) /
    (1-(2+r)*e)

variable {r : ℝ}

theorem moved_cubic (h : 0 ≤ r) :
    Cubic (moved 0 r) (-r/(r+1)) (r/(r+1)) (-r^2/(r+1))
      (r^2*(r+2)*(2*zetaSum 3-1)/(r+1)) := by
  have k := moved_eq (x := 0) (y := r) le_rfl
  simp only [add_zero,zero_mul,div_one,mul_one] at k
  refine Cubic.change (f := fun e => -r*(1-(1+r)*e)*bubble 0 r e) ?_ (EventuallyEq.symm k)
  apply (((slope 1 (1+r)).scale (-r)).times (bubble_cubic 0 r (by positivity))).coeffs
  all_goals try unfold coeff
  all_goals field_simp; ring

theorem triangle_cubic (h : 0 ≤ r) :
    Cubic (triangle r) (1/((r+1)*(r+2))) ((2*r+1)/((r+1)*(r+2)))
      ((3*r^2+7*r+3)/((r+1)*(r+2)))
      (((2*r+3)*(2*r^2+6*r+3)-2*(2*r^3+8*r^2+10*r+3)*zetaSum 3)/((r+1)*(r+2))) := by
  have l := (moved_cubic h).minus (moved_cubic (show 0 ≤ r+1 by positivity))
  have b := (bubble_cubic 0 r (by positivity)).minus (bubble_cubic 1 r (by positivity))
  apply (l.plus ((Cubic.variable_eq.scale r).times b)).divide (slope 1 (2+r)) one_ne_zero
  all_goals field_simp; ring

theorem triangle₁ :
    Cubic (triangle 1) (1/6) (1/2) (13/6) (55/6-23/3*zetaSum 3) := by
  apply (triangle_cubic zero_le_one).coeffs <;> ring

theorem triangle₂ :
    Cubic (triangle 2) (1/12) (5/12) (29/12) (161/12-71/6*zetaSum 3) := by
  apply (triangle_cubic (r := 2) (by norm_num)).coeffs <;> ring

def fourA (e : ℝ) :=
  (moved 0 1 e*triangle 2 e - moved 0 3 e*triangle 1 e)/(1-3*e)

theorem fourA_cubic : Cubic fourA (1/12) (1/3) (19/12) (43/6-10/3*zetaSum 3) := by
  apply (((moved_cubic zero_le_one).times triangle₂).minus
    ((moved_cubic (r := 3) (by norm_num)).times triangle₁)).divide (slope 1 3) one_ne_zero <;> ring

end
end Theory.PlaneWave.Diagram
