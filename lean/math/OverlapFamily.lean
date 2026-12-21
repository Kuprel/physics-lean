import math.OverlapThree

/-!
# A continuum of three-level sources

Only the shared component changes the three overlaps. It has
probability r in the first state and r^5 in the second.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}

variable {r : ℝ}

def sourceP (r : ℝ) : Fin 3 → ℝ := ![r,1-r,0]
def sourceQ (r : ℝ) : Fin 3 → ℝ := ![r^5,0,1-r^5]

theorem stateP (p : 0 < r) (q : r ≤ 1) :
    (diagR (sourceP r)).PosSemidef ∧ (diagR (sourceP r)).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have h : 0 ≤ sourceP r i := by
      fin_cases i
      · exact p.le
      · exact sub_nonneg.mpr q
      exact le_rfl
    exact Complex.nonneg_iff.mpr ⟨h,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  simp [sourceP,Fin.sum_univ_succ]

theorem stateQ (p : 0 < r) (q : r ≤ 1) :
    (diagR (sourceQ r)).PosSemidef ∧ (diagR (sourceQ r)).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have h : 0 ≤ sourceQ r i := by
      fin_cases i
      · exact (pow_pos p 5).le
      · exact le_rfl
      exact sub_nonneg.mpr (pow_le_one₀ p.le q)
    exact Complex.nonneg_iff.mpr ⟨h,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  simp [sourceQ,Fin.sum_univ_succ]

theorem family (p : 0 < r) :
    quantumAffinity (diagR (sourceP r)) (diagR (sourceQ r)) = r^3 ∧
    petz (diagR (sourceP r)) (diagR (sourceQ r)) (3/4) = r^2 ∧
    petz (diagR (sourceQ r)) (diagR (sourceP r)) (3/4) = r^4 := by
  have a : r^(3/4:ℝ) * (r^5)^(1/4:ℝ) = r^2 := by
    rw [← Real.rpow_natCast_mul p.le,← Real.rpow_add p]
    norm_num
  have b : (r^5)^(3/4:ℝ) * r^(1/4:ℝ) = r^4 := by
    rw [← Real.rpow_natCast_mul p.le,← Real.rpow_add p,
      show (↑(5:ℕ):ℝ)*(3/4)+1/4 = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  have c : √r * √(r^5) = r^3 := by
    rw [← Real.sqrt_mul p.le,show r*r^5 = (r^3)^2 by ring,Real.sqrt_sq (pow_pos p _).le]
  rw [quantumAffinity,diagonal_product,diagonal_reading,diagonal_reading,
    directed,directed,show 1-(3/4:ℝ) = 1/4 by norm_num]
  simp only [Fin.sum_univ_succ,sourceP,sourceQ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    a,b,c,one_mul,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),Real.sqrt_zero,mul_zero,zero_mul]
  simp

end
end Theory.OverlapDimension
