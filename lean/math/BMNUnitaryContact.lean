import math.BMNUnitaryWave

/-!
# The off-diagonal two-loop matrix element from the endpoints
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J m n : ℕ}

theorem edge_eq (h : 2 ≤ J) : edge J =
    Pi.single 0 1 + Pi.single (Fin.last J) 1 := by
  funext i
  have a : i = 0 ↔ i.val = 0 := Fin.ext_iff
  have b : i = Fin.last J ↔ i.val = J := Fin.ext_iff
  simp only [Pi.add_apply,Pi.single_apply,edge,a,b]
  split_ifs <;> simp_all
  omega

theorem dot_edge (h : 2 ≤ J) (m : ℕ) :
    mode J m ⬝ᵥ edge J = 2*scale J m*cos (angle J m) := by
  rw [edge_eq h,dotProduct_add,dotProduct_single_one,dotProduct_single_one]
  have e := mode_even J m 0 (Nat.zero_le J)
  rw [Nat.sub_zero,read_at _ le_rfl,read_at _ (Nat.zero_le _)] at e
  change mode J m (Fin.last J) = mode J m 0 at e
  rw [e]
  simp [mode,cosine]
  ring

theorem project (J n : ℕ) :
    boundary J *ᵥ mode J n = (scale J n*cos (angle J n)) • edge J := by
  have e : cos (((J:ℝ)+1)*angle J n)^2 = 1 := by
    linarith [sin_sq_add_cos_sq (((J:ℝ)+1)*angle J n),congrArg (fun x : ℝ => x^2)
      (resonance J n)]
  rw [mode,cosine_eq,mulVec_smul,mulVec_smul,endpoint,boundary_value,
    ← cos_nat_mul_pi,← nodes J n,smul_smul,smul_smul]
  congr 1
  linear_combination scale J n * cos (angle J n) * e

theorem contact_element (h : 2 ≤ J) (m n : ℕ) :
    mode J m ⬝ᵥ boundary J *ᵥ mode J n =
      2*scale J m*scale J n*cos (angle J m)*cos (angle J n) := by
  rw [project,dotProduct_smul,smul_eq_mul,dot_edge h]
  ring

theorem factor_eigen (J n : ℕ) :
    factor J * eigen (angle J n) = firstCoeff J n := by
  unfold factor eigen firstCoeff
  ring

theorem scale_cancel (J n : ℕ) :
    firstCoeff J n * scale J n = firstCoeff J n * √(2/((J:ℝ)+1)) := by
  by_cases e : n = 0
  · simp [e,angle,firstCoeff]
  simp [scale,Modes.multiplicity,e]

def amplitude (J m n : ℕ) (g : ℝ) :=
  mode J m ⬝ᵥ chain J (factor J * g) *ᵥ mode J n

theorem contact_formula (hJ : 2 ≤ J) (hm : 2*m ≤ J) (hn : 2*n ≤ J) (g : ℝ) :
    amplitude J m n g =
      (if m = n then g*firstCoeff J n - g^2*firstCoeff J n^2/4 else 0) -
      g^2*firstCoeff J m*firstCoeff J n*cos (angle J m)*cos (angle J n)/((J:ℝ)+1) := by
  have t : scale J m * scale J n * firstCoeff J m * firstCoeff J n =
      2/((J:ℝ)+1) * firstCoeff J m * firstCoeff J n := by
    rw [show scale J m * scale J n * firstCoeff J m * firstCoeff J n =
      (firstCoeff J m * scale J m)*(firstCoeff J n * scale J n) by ring,
      scale_cancel,scale_cancel J n,mul_mul_mul_comm,← sq,sq_sqrt (by positivity)]
    ring
  unfold amplitude chain
  simp only [add_mulVec,smul_mulVec,contact,dotProduct_add,dotProduct_smul,smul_eq_mul,
    left_action hJ,mode_eigen hJ,mulVec_smul,contact_element hJ,orthonormal hJ hm hn]
  simp only [← factor_eigen] at t ⊢
  by_cases e : m = n
  · subst m
    rw [ite_eq_left rfl,ite_eq_left rfl]
    linear_combination -g^2*cos (angle J n)*cos (angle J n)/2*t
  rw [ite_eq_right e,ite_eq_right e]
  linear_combination -g^2*cos (angle J m)*cos (angle J n)/2*t

theorem trace_diag (hJ : 2 ≤ J) (hn : 2*n ≤ J) (g : ℝ) :
    amplitude J n n g = quadratic J n g := by
  rw [contact_formula hJ hn hn,ite_eq_left rfl,quadratic,secondCoeff]
  ring

end
end Theory.PlaneWave.Comparison
