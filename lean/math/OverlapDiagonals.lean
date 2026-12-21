import math.OverlapQuadrature

/-!
# Explicit diagonal states from a two-point measure

The third coordinate carries only the shortfall of the fourth
moment. All powers have positive exponents, also on a zero entry.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder

def lawP (w : ℝ) : Fin 3 → ℝ := ![w,1-w,0]
def lawQ (w d e : ℝ) : Fin 3 → ℝ := ![w*d^4,(1-w)*e^4,1-nodes w d e 4]

theorem diagonal_density {P : Fin 3 → ℝ} (p : ∀ i, 0 ≤ P i) (q : ∑ i, P i = 1) :
    (diagR P).PosSemidef ∧ (diagR P).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨p i,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum,q,Complex.ofReal_one]

theorem lawP_state (p : 0 ≤ w) (q : w ≤ 1) :
    (diagR (lawP w)).PosSemidef ∧ (diagR (lawP w)).trace = 1 := by
  apply diagonal_density
  · intro i
    fin_cases i
    · exact p
    · exact sub_nonneg.mpr q
    exact le_rfl
  simp [lawP,Fin.sum_univ_succ]

theorem lawQ_state (p : 0 ≤ w) (q : w ≤ 1) (k : nodes w d e 4 ≤ 1) :
    (diagR (lawQ w d e)).PosSemidef ∧ (diagR (lawQ w d e)).trace = 1 := by
  apply diagonal_density
  · intro i
    fin_cases i
    · exact mul_nonneg p (by positivity : 0 ≤ d^4)
    · exact mul_nonneg (sub_nonneg.mpr q) (by positivity : 0 ≤ e^4)
    exact sub_nonneg.mpr k
  simp [lawQ,nodes,Fin.sum_univ_succ]
  ring

theorem coordinate (p : 0 ≤ w) (q : 0 ≤ d) :
    √w*√(w*d^4) = w*d^2 ∧
    w^(3/4:ℝ)*(w*d^4)^(1/4:ℝ) = w*d ∧
    (w*d^4)^(3/4:ℝ)*w^(1/4:ℝ) = w*d^3 := by
  have a : w^(3/4:ℝ)*w^(1/4:ℝ) = w := by
    change w^(3/4:ℝ) * fourth w = w
    rw [← (fourth_prop p).2.2.2,← pow_succ,(fourth_prop p).2.1]
  refine ⟨?_,?_,?_⟩
  · rw [Real.sqrt_mul p,← mul_assoc,Real.mul_self_sqrt p,
      show d^4 = (d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  · rw [Real.mul_rpow p (by positivity),← mul_assoc,a,
      ← Real.rpow_natCast_mul q,show (↑(4:ℕ):ℝ)*(1/4) = 1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow p (by positivity),mul_right_comm,a,
    ← Real.rpow_natCast_mul q,show (↑(4:ℕ):ℝ)*(3/4) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

theorem compute (x : 0 ≤ d) (y : 0 ≤ e) (p : 0 ≤ w) (q : w ≤ 1) :
    quantumAffinity (diagR (lawP w)) (diagR (lawQ w d e)) = nodes w d e 2 ∧
    petz (diagR (lawP w)) (diagR (lawQ w d e)) (3/4) = nodes w d e 1 ∧
    petz (diagR (lawQ w d e)) (diagR (lawP w)) (3/4) = nodes w d e 3 := by
  obtain ⟨a,b,c⟩ := coordinate p x
  obtain ⟨i,j,k⟩ := coordinate (sub_nonneg.mpr q) y
  rw [quantumAffinity,diagonal_product,diagonal_reading,diagonal_reading,
    directed,directed,show 1-(3/4:ℝ) = 1/4 by norm_num]
  simp only [Fin.sum_univ_succ,lawP,lawQ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    a,b,c,i,j,k,one_mul,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),Real.sqrt_zero,mul_zero,zero_mul]
  simp [nodes]

end
end Theory.OverlapDimension
