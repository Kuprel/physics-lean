import math.BMNThreeContact
import math.BMNThreeWaves

/-!
# Solving the contact and momentum equations to second order
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Real

def outerWeight (J : ℕ) (x : ℝ) :=
  -2*sin x^2*(1-2*sin x^2)*cos ((J:ℝ)*x)

def innerWeight (J : ℕ) (x : ℝ) :=
  -16*sin x^4*cos ((J:ℝ)*x)*
    (3-2*sin x^2+(4*cos x^2-2*sin x^2)/((J:ℝ)+1))

def secondTurn (J : ℕ) (x : ℝ) :=
  32*sin x^5*cos x/((J:ℝ)+1)*(1+2*cos x^2+(6*cos x^2-2*sin x^2)/((J:ℝ)+1))

def liftEnergy (J : ℕ) (x : ℝ) :=
  eigen x^3/8 - eigen x*turn J x*velocity x/2 +
    turn J x^2*acceleration x/2 + secondTurn J x*velocity x

theorem outer_balance (J : ℕ) (x : ℝ) :
    outerWeight J x + cos ((J:ℝ)*x)*contactPoly (eigen x)/4 - height J x/4 = 0 := by
  unfold outerWeight contactPoly height eigen
  ring

theorem inner_balance (J n : ℕ) :
    let x := angle J n
    innerWeight J x - eigen x*outerWeight J x +
      cos ((J:ℝ)*x)*(5*eigen x/2-3*contactPoly (eigen x))
      - (eigen x*height J x + traceForce J x)/4 = 0 := by
  dsimp only
  unfold innerWeight outerWeight contactPoly traceForce traceValue height eigen turn velocity
  rw [boundary_value]
  field_simp
  ring

theorem height_balance (J n : ℕ) :
    let x := angle J n
    turn J x^2*stress J x/2 + secondTurn J x*pressure J x -
      eigen x*innerWeight J x - turn J x*velocity x*height J x = 0 := by
  dsimp only
  unfold stress pressure turn secondTurn innerWeight height eigen velocity
  rw [resonance,boundary_value]
  have e := sin_sq_add_cos_sq (angle J n)
  field_simp
  linear_combination -4096*sin (angle J n)^6*cos (angle J n)*((J:ℝ)+1)^2*
    cos (((J:ℝ)+1)*angle J n)*e

end
end Theory.PlaneWave.ThreeLoop
