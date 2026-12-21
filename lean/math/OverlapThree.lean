import math.RenyiQuantum

/-!
# A diagonal qutrit pair with explicit exact readings

Only the first outcome is shared. The two other outcomes account
for the remaining mass of the respective states.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

def first : Fin 3 → ℝ := ![4/9,5/9,0]
def second : Fin 3 → ℝ := ![9/64,0,55/64]

theorem product_eval {a b : ℝ} (p : 0 < a) (q : 0 < b) (e : a*b = 1/16) :
    a ^ (3/4:ℝ) * b ^ (1/4:ℝ) = √a / 2 := by
  have z : ((1/16:ℝ) ^ (1/4:ℝ)) = 1/2 := by
    rw [show (1/16:ℝ) = (1/2)^4 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  rw [show (3/4:ℝ) = (1/2)+(1/4) by ring,Real.rpow_add p,mul_assoc,← Real.mul_rpow p.le q.le,
    e,z,Real.sqrt_eq_rpow]
  ring

theorem first_state : (diagR first).PosSemidef ∧ (diagR first).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have p : 0 ≤ first i := by fin_cases i <;> norm_num [first]
    exact Complex.nonneg_iff.mpr ⟨p,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  norm_num [first,Fin.sum_univ_succ]

theorem second_state : (diagR second).PosSemidef ∧ (diagR second).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have p : 0 ≤ second i := by fin_cases i <;> norm_num [second]
    exact Complex.nonneg_iff.mpr ⟨p,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  norm_num [second,Fin.sum_univ_succ]

theorem qutrit :
    quantumAffinity (diagR first) (diagR second) = 1/4 ∧
    petz (diagR first) (diagR second) (3/4) = 1/3 ∧
    petz (diagR second) (diagR first) (3/4) = 3/16 := by
  have a := product_eval (by norm_num : (0:ℝ) < 4/9) (by norm_num : (0:ℝ) < 9/64) (by norm_num)
  have b := product_eval (by norm_num : (0:ℝ) < 9/64) (by norm_num : (0:ℝ) < 4/9) (by norm_num)
  have c : √(4/9:ℝ) = 2/3 := by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have d : √(9/64:ℝ) = 3/8 := by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [quantumAffinity,diagonal_product,diagonal_reading,diagonal_reading,
    directed,directed,show 1-(3/4:ℝ) = 1/4 by norm_num]
  simp only [Fin.sum_univ_succ,first,second,Matrix.cons_val_zero,Matrix.cons_val_succ,
    a,b,c,d,one_mul,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),Real.sqrt_zero,mul_zero,zero_mul]
  norm_num

end
end Theory.OverlapDimension
