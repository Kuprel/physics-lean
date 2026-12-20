import math.BMNThreeEdges

/-!
# The four-site term applied to an unperturbed standing wave
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ}

def contactPoly (a : ℝ) := 3*a/4-a^2/16

theorem standing_zero (J : ℕ) (x : ℝ) :
    read (standing J x) 0 = cos ((J:ℝ)*x) := by
  rw [standing_read _ (Nat.zero_le _)]
  simp

theorem edge_mode (hJ : 2 ≤ J) (x : ℝ) :
    edge J ⬝ᵥ standing J x = 2*cos ((J:ℝ)*x) := by
  rw [edge_dot hJ (standing_even _ _),standing_zero]

theorem inner_wall (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    wall J 1 ⬝ᵥ standing J x = eigen x*cos ((J:ℝ)*x)/2 := by
  dsimp only
  rw [wall_one hJ,smul_dotProduct,← paired,length_eigen hJ,dotProduct_smul,edge_mode hJ]
  simp only [smul_eq_mul]
  ring

theorem outer_wall (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    wall J 2 ⬝ᵥ standing J x = 2*contactPoly (eigen x)*cos ((J:ℝ)*x) := by
  dsimp only
  rw [wall_two hJ,add_dotProduct,smul_dotProduct,smul_dotProduct,← paired,← paired,
    length_eigen hJ,dotProduct_smul,dotProduct_smul,← paired,length_eigen hJ,
    dotProduct_smul,edge_mode hJ]
  simp only [smul_eq_mul,contactPoly]
  ring

theorem third_standing (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    let a := eigen x
    let χ := cos ((J:ℝ)*x)
    third J *ᵥ standing J x = (a^3/8) • standing J x +
      (χ*(5*a/2-3*contactPoly a)) • (first J *ᵥ edge J) +
      (χ*contactPoly a/4) • (first J *ᵥ (first J *ᵥ edge J)) := by
  dsimp only
  rw [third,add_mulVec,add_mulVec,cube,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    length_eigen hJ,mulVec_smul,length_eigen hJ,mulVec_smul,mulVec_smul,length_eigen hJ,
    smul_mulVec,smul_mulVec,outer_apply,outer_apply,inner_wall hJ,outer_wall hJ,
    wall_one hJ,wall_two hJ]
  module

end
end Theory.PlaneWave.ThreeLoop
