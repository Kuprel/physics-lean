import math.BMNThreeResponse

/-!
# The two-loop contact acting on the first wave correction
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ} {u : Line J}

def height (J : ℕ) (x : ℝ) := eigen x*cos ((J:ℝ)*x)/4
def traceValue (J : ℕ) (x : ℝ) :=
  turn J x*(J:ℝ)*cos (((J:ℝ)+1)*x)*sin x + height J x
def traceForce (J : ℕ) (x : ℝ) :=
  eigen x*traceValue J x + turn J x*velocity x*cos ((J:ℝ)*x) + 4*height J x

theorem correction_eq (J : ℕ) (x : ℝ) :
    correction J x = turn J x • tangent J x + height J x • edge J := rfl

theorem boundary_even (hu : EvenLine u) : boundary J *ᵥ u = read u 0 • edge J := by
  funext i
  rw [boundary,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,← read_val u i]
  unfold edge
  have t : read u J = read u 0 := by simpa using hu 0 (by omega)
  split
  · next h => rcases h with h|h <;> simp [h,t]
  · simp

theorem edge_zero (J : ℕ) : read (edge J) 0 = 1 := by
  rw [read_at _ (Nat.zero_le _)]
  simp [edge]

theorem force_zero (hJ : 2 ≤ J) : read (first J *ᵥ edge J) 0 = 4 := by
  rw [first_zero hJ,edge_zero,read_at _ (by omega : 1 ≤ J)]
  simp [edge,show 1 ≠ J by omega]

theorem tangent_zero (J n : ℕ) :
    let x := angle J n
    read (tangent J x) 0 = (J:ℝ)*cos (((J:ℝ)+1)*x)*sin x := by
  dsimp only
  rw [read_at _ (Nat.zero_le _)]
  simp only [tangent,Nat.cast_zero,mul_zero,zero_sub,neg_mul,sin_neg,neg_neg]
  rw [show (J:ℝ)*angle J n = ((J:ℝ)+1)*angle J n - angle J n by ring,
    sin_sub,resonance]
  ring

theorem correction_zero (J n : ℕ) :
    read (correction J (angle J n)) 0 = traceValue J (angle J n) := by
  rw [correction_eq,read_add,read_scale,read_scale,tangent_zero,edge_zero,traceValue]
  ring

theorem first_correction (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    first J *ᵥ correction J x = eigen x • correction J x +
      (turn J x*velocity x) • standing J x + height J x • (first J *ᵥ edge J) := by
  dsimp only
  have b : turn J (angle J n)*pressure J (angle J n) =
      eigen (angle J n)*height J (angle J n) := by
    unfold height
    linear_combination correction_edge J n
  rw [correction_eq,mulVec_add,mulVec_smul,mulVec_smul,tangent_equation hJ,
    smul_add,smul_smul _ (pressure _ _),b]
  module

theorem force_edge (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    boundary J *ᵥ (first J *ᵥ correction J x) = traceForce J x • edge J := by
  dsimp only
  rw [boundary_even (first_even (correction_even _ _)),first_correction hJ,
    read_add,read_add,read_scale,read_scale,read_scale,correction_zero,
    standing_zero,force_zero hJ,traceForce,mul_comm (height _ _) 4]

theorem second_correction (hJ : 2 ≤ J) (n : ℕ) :
    let x := angle J n
    let a := eigen x
    let h := height J x
    second J *ᵥ correction J x = (-a^2/4) • correction J x +
      (-a*turn J x*velocity x/2) • standing J x +
      (-(a*h+traceForce J x)/4) • (first J *ᵥ edge J) +
      (-h/4) • (first J *ᵥ (first J *ᵥ edge J)) := by
  dsimp only
  rw [PlaneWave.contact,force_edge hJ,first_correction hJ]
  simp only [mulVec_add,mulVec_smul,length_eigen hJ,first_correction hJ]
  module

end
end Theory.PlaneWave.ThreeLoop
