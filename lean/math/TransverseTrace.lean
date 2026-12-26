import Mathlib
import math.Irreducible

/-! # The transverse traceless projection of a spatial tensor -/
namespace Theory.TransverseTrace
open Matrix
noncomputable section

abbrev I := Fin 3
abbrev M := Matrix I I ℝ
abbrev V := I → ℝ

def N (v : V) := vecMulVec v v
def P (v : V) : M := 1 - N v
def block (v : V) (Q : M) := P v * Q * P v
def TT (v : V) (Q : M) := block v Q - (trace (block v Q)/2) • P v
def stf (Q : M) := Q - (trace Q / 3) • (1 : M)
def value (Q : M) (v : V) := v ⬝ᵥ (Q *ᵥ v)

variable {v : V} {Q : M}

theorem normal (hw : v ⬝ᵥ v = 1) : P v *ᵥ v = 0 := by
  rw [P, N, sub_mulVec, one_mulVec, vecMulVec_mulVec,hw]
  simp

theorem idempotent (hw : v ⬝ᵥ v = 1) : P v * P v = P v := by
  conv_lhs => rhs; rw [P,N]
  rw [mul_sub,mul_one,mul_vecMulVec,normal hw]
  simp

theorem rank (hw : v ⬝ᵥ v = 1) : trace (P v) = 2 := by
  rw [P,N,trace_sub,trace_one,trace_vecMulVec,hw]
  norm_num [I]

theorem symmetric (v : V) : (P v)ᵀ = P v := by
  rw [P,transpose_sub,transpose_one,N,transpose_vecMulVec]

theorem properties (hw : v ⬝ᵥ v = 1) (hs : Qᵀ = Q) :
    (TT v Q)ᵀ = TT v Q ∧ TT v Q *ᵥ v = 0 ∧ trace (TT v Q) = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [TT,transpose_sub,transpose_smul,block,transpose_mul,transpose_mul,
      symmetric,hs,Matrix.mul_assoc]
  · rw [TT,sub_mulVec,smul_mulVec,block,← mulVec_mulVec,normal hw,mulVec_zero,
      smul_zero,sub_zero]
  · rw [TT,trace_sub,trace_smul,rank hw,smul_eq_mul]
    ring

theorem trace_free (Q : M) : trace (stf Q) = 0 := by
  simp [stf,trace_sub,trace_smul,I]

theorem linear (v : V) (a : ℝ) (Q : M) :
    TT v (a • Q) = a • TT v Q := by
  rw [TT,TT,block,block,Matrix.mul_smul,smul_mul,trace_smul,smul_eq_mul,
    smul_sub,smul_smul,mul_div_assoc]

theorem subtract (v : V) (Q B : M) :
    TT v (Q - B) = TT v Q - TT v B := by
  simp only [TT,block,mul_sub,sub_mul,trace_sub,sub_div,sub_smul]
  abel

theorem drops_trace (hw : v ⬝ᵥ v = 1) (Q : M) : TT v (stf Q) = TT v Q := by
  rw [stf,subtract,linear,show TT v 1 = 0 by
    rw [TT,block,mul_one,idempotent hw,rank hw,div_self (by norm_num),one_smul,sub_self],
    smul_zero,sub_zero]

theorem norm_sq (hs : Qᵀ = Q) :
    trace (Q * Q) = ∑ i, ∑ j, (Q i j)^2 := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Q j i = Q i j from congrArg (fun B : M => B i j) hs, sq]

theorem trN (Q : M) (v : V) : trace (Q * N v) = value Q v := by
  rw [N,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,value]

theorem trNN (Q : M) (v : V) :
    trace (Q * N v * (Q * N v)) = value Q v ^ 2 := by
  rw [N,mul_vecMulVec,vecMulVec_mul_vecMulVec,trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (Q *ᵥ v),value,sq]

theorem trBlock (hw : v ⬝ᵥ v = 1) (Q : M) :
    trace (block v Q) = trace Q - value Q v := by
  rw [block,trace_mul_cycle,idempotent hw,trace_mul_comm,P,mul_sub,mul_one,
    trace_sub,trN]

theorem trace_square (hw : v ⬝ᵥ v = 1) (Q : M) :
    trace (block v Q * block v Q) =
      trace (Q * Q) - 2*value (Q * Q) v + value Q v ^ 2 := by
  have h : block v Q * P v = block v Q := by
    rw [block,Matrix.mul_assoc (P v * Q),idempotent hw]
  rw [show block v Q * block v Q = block v Q * Q * P v by
    conv_lhs => rhs; rw [block]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h]]
  rw [trace_mul_cycle, show P v * block v Q = block v Q by
    rw [block,← Matrix.mul_assoc,← Matrix.mul_assoc,idempotent hw]]
  rw [block,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc Q (P v) Q,← Matrix.mul_assoc]
  simp only [P,mul_sub,sub_mul,mul_one,trace_sub]
  rw [trace_mul_cycle Q (N v) Q, trN, Matrix.mul_assoc (Q * N v),trNN]
  ring

theorem contraction (hw : v ⬝ᵥ v = 1) (ht : trace Q = 0) :
    trace (TT v Q * TT v Q) =
      trace (Q * Q) - 2*value (Q * Q) v + value Q v ^ 2/2 := by
  have h : block v Q * P v = block v Q := by
    rw [block,Matrix.mul_assoc (P v * Q),idempotent hw]
  have h' : P v * block v Q = block v Q := by
    rw [block,← Matrix.mul_assoc,← Matrix.mul_assoc,idempotent hw]
  simp only [TT,sub_mul,mul_sub,smul_mul,Matrix.mul_smul,h,h',idempotent hw,trace_sub,
    trace_smul,smul_eq_mul,rank hw,trace_square hw,trBlock hw,ht]
  ring

end
end Theory.TransverseTrace
