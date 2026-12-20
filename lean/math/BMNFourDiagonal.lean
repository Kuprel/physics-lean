import math.BMNFourRing
import math.BMNFourTrial

/-!
# Matrix elements of the propagating and contact interactions
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Real ThreeLoop Matrix
variable {J n : ℕ}

theorem first_two (hJ : 3 ≤ J) (u : Line J) :
    read (first J *ᵥ u) 2 = 4*(2*read u 2-read u 1-read u 3) := by
  rw [first,smul_mulVec,read_scale,read_jump _ _ (by omega : 2 ≤ J)]
  norm_num [backward,forward,hJ]
  ring

theorem far_wall (hJ : 3 ≤ J) (n : ℕ) :
    let x := angle J n
    wall J 3 ⬝ᵥ standing J x =
      (2-eigen x/4)*(2*contactPoly (eigen x)*cos ((J:ℝ)*x)) := by
  have j : 2 ≤ J := by omega
  have a := standing_even J (angle J n)
  have c := inner_wall j n
  have b := outer_wall j n
  have d := first_two hJ (standing J (angle J n))
  dsimp only at c b ⊢
  rw [length_eigen j,read_scale] at d
  rw [wall_dot a (by omega : 1 ≤ J),standing_zero] at c
  rw [wall_dot a j,standing_zero] at b
  rw [wall_dot a hJ,standing_zero]
  linear_combination (2-eigen (angle J n)/4)*b - c - d/2

theorem contacts_dot (u : Line J) (β δ : ℝ) :
    let x := wall J 1 ⬝ᵥ u
    let y := wall J 2 ⬝ᵥ u
    let z := wall J 3 ⬝ᵥ u
    u ⬝ᵥ (contacts J β δ *ᵥ u) = mix β δ x y z x y z := by
  dsimp only
  simp only [contacts,sub_mulVec,add_mulVec,smul_mulVec,pair_apply,dotProduct_add,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,dotProduct_comm u (wall J _),FourLoop.mix]
  ring

def diagonalTerm (β δ p k : ℝ) :=
  let x := p*k/2
  let y := 2*contactPoly p*k
  let z := (2-p/4)*y
  mix β δ x y z x y z

theorem matrix_element (hJ : 3 ≤ J) (n : ℕ) (β δ : ℝ) :
    let x := angle J n
    let u := standing J x
    u ⬝ᵥ (operator J β δ *ᵥ u) =
      -5*eigen x^4/64*(u ⬝ᵥ u) + diagonalTerm β δ (eigen x) (front J x) := by
  dsimp only
  have j : 2 ≤ J := by omega
  simp only [operator,add_mulVec,dotProduct_add,contacts_dot,inner_wall j,outer_wall j,far_wall hJ,
    fourthPower,smul_mulVec,← mulVec_mulVec,mulVec_smul,length_eigen j,dotProduct_smul,smul_eq_mul,
    diagonalTerm,front]
  ring

theorem step_dot (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    let u := standing J x
    u ⬝ᵥ step J = 2*front J x*eigen x ∧
    u ⬝ᵥ step₂ J = 2*front J x*eigen x^2 ∧
    u ⬝ᵥ step₃ J = 2*front J x*eigen x^3 := by
  dsimp only
  simp only [step₃,step₂,step,paired,length_eigen hJ,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm _ (edge J),edge_mode hJ,front]
  constructor
  · ring
  constructor <;> ring

end
end Theory.PlaneWave.FourLoop
