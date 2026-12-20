import math.BMNThreeShifts

/-!
# The third-order identity for every cyclic separation
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ}

def secondCorrection (J : ℕ) (x : ℝ) :=
  (turn J x^2/2) • bend J x + secondTurn J x • tangent J x +
    innerWeight J x • edge J + outerWeight J x • (first J *ᵥ edge J)

theorem secondCorrection_even (J : ℕ) (x : ℝ) : EvenLine (secondCorrection J x) :=
  ((((bend_even _ _).smul _).add ((tangent_even _ _).smul _)).add ((edge_even _).smul _)).add
    ((first_even (edge_even _)).smul _)

theorem balance (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    first J *ᵥ secondCorrection J x + second J *ᵥ correction J x + third J *ᵥ standing J x =
      eigen x • secondCorrection J x + shift J x • correction J x +
        liftEnergy J x • standing J x := by
  dsimp only
  let x := angle J n
  have e :
      first J *ᵥ secondCorrection J x + second J *ᵥ correction J x + third J *ᵥ standing J x -
      (eigen x • secondCorrection J x + shift J x • correction J x +
        liftEnergy J x • standing J x) =
      (turn J x^2*stress J x/2 + secondTurn J x*pressure J x -
        eigen x*innerWeight J x - turn J x*velocity x*height J x) • edge J +
      (innerWeight J x - eigen x*outerWeight J x +
        cos ((J:ℝ)*x)*(5*eigen x/2-3*contactPoly (eigen x))
        - (eigen x*height J x + traceForce J x)/4) • (first J *ᵥ edge J) +
      (outerWeight J x + cos ((J:ℝ)*x)*contactPoly (eigen x)/4 - height J x/4) •
        (first J *ᵥ (first J *ᵥ edge J)) := by
    dsimp only [x]
    rw [third_standing hJ,second_correction hJ,← correction_bulk,correction_eq]
    simp only [secondCorrection,liftEnergy,mulVec_add,mulVec_smul,
      bend_equation hJ,tangent_equation hJ]
    module
  dsimp only [x] at e
  rw [height_balance,inner_balance,outer_balance,zero_smul,zero_smul,zero_smul,
    add_zero,add_zero] at e
  exact sub_eq_zero.mp e

end
end Theory.PlaneWave.ThreeLoop
