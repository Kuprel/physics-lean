import math.BMNSinc

/-!
# Separating the length corrections to the first two coefficients
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real

def firstTail (d s c : ℝ) := 1 - (1-d)^2 * c * (1+s)

def secondTail (h d s c : ℝ) :=
  10 - 20*d + 15*d^2 - 4*d^3 +
    (1-d)^4 * ((1+4*d)*c*(1+s)*(1+s^2) + 4*h^2*d*s^6)

theorem first_algebra {d s c : ℝ} (e : 1-s = d^2*c) :
    (1-d)^2*s^2 = 1-2*d+d^2*firstTail d s c := by
  unfold firstTail
  linear_combination (-(1-d)^2*(1+s))*e

theorem second_algebra (h : ℝ) {d s c : ℝ} (e : 1-s = d^2*c) :
    1 - (1-d)^4*s^4*(1+4*d*(1-(h*d*s)^2)) = d^2*secondTail h d s c := by
  unfold secondTail
  linear_combination ((1-d)^4*(1+4*d)*(1+s)*(1+s^2))*e

theorem first_factor (J n : ℕ) :
    firstCoeff J n = (n:ℝ)^2 * ((1-spacing J)^2*shape J n^2) := by
  rw [firstCoeff,identity,angle,spacing]
  field_simp
  ring

theorem first_finite (J n : ℕ) :
    firstCoeff J n = (n:ℝ)^2 * (1-2*spacing J +
      spacing J^2*firstTail (spacing J) (shape J n) (curvature J n)) := by
  rw [first_factor,first_algebra (shape_eq J n)]

theorem second_factor (J n : ℕ) :
    secondCoeff J n = -(n:ℝ)^4/4 * ((1-spacing J)^4*shape J n^4*
      (1+4*spacing J*(1-(phaseSize n*spacing J*shape J n)^2))) := by
  have e : cos (angle J n)^2 = 1 - (phaseSize n*spacing J*shape J n)^2 := by
    rw [← scaled_angle,← identity]
    linear_combination sin_sq_add_cos_sq (angle J n)
  rw [secondCoeff,first_factor,e,show
    (1 - (phaseSize n*spacing J*shape J n)^2)/((J:ℝ)+1) =
    (1 - (phaseSize n*spacing J*shape J n)^2)*spacing J by rw [spacing]; ring]
  ring

theorem second_finite (J n : ℕ) :
    secondCoeff J n + (n:ℝ)^4/4 =
      (n:ℝ)^4/4 * (spacing J^2*secondTail (phaseSize n) (spacing J)
        (shape J n) (curvature J n)) := by
  rw [← second_algebra _ (shape_eq J n),second_factor]
  ring

end
end Theory.PlaneWave
