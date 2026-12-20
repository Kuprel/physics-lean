import math.BMNThreeBalance

/-!
# An exact fourth-order residual for the corrected cyclic wave
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix
variable {J : ℕ}

def wave (J n : ℕ) (t : ℝ) :=
  trial J n t + t^2 • secondCorrection J (angle J n)

def forecast (J n : ℕ) (t : ℝ) :=
  prediction J n t + t^3*liftEnergy J (angle J n)

def fourth (J n : ℕ) :=
  let x := angle J n
  second J *ᵥ secondCorrection J x - shift J x • secondCorrection J x +
    third J *ᵥ correction J x - liftEnergy J x • correction J x

def fifth (J n : ℕ) :=
  let x := angle J n
  third J *ᵥ secondCorrection J x - liftEnergy J x • secondCorrection J x

theorem wave_even (J n : ℕ) (t : ℝ) : EvenLine (wave J n t) :=
  (trial_even _ _ _).add ((secondCorrection_even _ _).smul _)

theorem residual (hJ : 2 ≤ J) (n : ℕ) (t : ℝ) :
    matrix J t *ᵥ wave J n t - forecast J n t • wave J n t =
      t^4 • (fourth J n + t • fifth J n) := by
  have l := cancellation hJ n
  have m := balance hJ n
  dsimp only at l m
  rw [← eq_sub_iff_add_eq] at l
  rw [← eq_sub_iff_add_eq,← eq_sub_iff_add_eq] at m
  simp only [matrix,chain,wave,trial,forecast,prediction,fourth,fifth,add_mulVec,smul_mulVec,
    mulVec_add,mulVec_smul,length_eigen hJ,l,m]
  module

end
end Theory.PlaneWave.ThreeLoop
