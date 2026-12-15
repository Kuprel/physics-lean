import FromAxioms.StableRecords

/-!
# A finite quantum switch

The second factor selects the order in which the target meets two labs.
An X measurement of the control distinguishes a coherent switch of X and Z
from a random order. After dephasing, each control block gives the usual
ordered instrument. The first outcome distribution ignores the later
setting. On separated tensor factors both marginals ignore the other
side's setting. Instruments may have many Kraus operators per outcome.
-/
namespace FromAxioms.QuantumOrder
open Matrix StableRecords Qubit Composite
open scoped Kronecker
noncomputable section

abbrev Bit := Fin 2
variable {N M : Type*} [Fintype N] [Fintype M]

def orders (U V : Mat N) : Bit → Mat N := ![V * U, U * V]

def run (U V D : Mat N) (C : Mat Bit) : Mat (N × Bit) :=
  blockDiagonal (orders U V) * (D ⊗ₖ C) * (blockDiagonal (orders U V))ᴴ

theorem switch_unitary [DecidableEq N] {U V : Mat N} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (blockDiagonal (orders U V))ᴴ * blockDiagonal (orders U V) = 1 := by
  rw [blockDiagonal_conjTranspose,← blockDiagonal_mul,← blockDiagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [orders,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U,← Matrix.mul_assoc Vᴴ V,hu,hv]

def dephase (D : Mat (N × Bit)) : Mat (N × Bit) :=
  Matrix.of fun i j => if i.2 = j.2 then D i j else 0

theorem block (U V D : Mat N) (C : Mat Bit) (q r : Bit) (i j : N) :
    run U V D C (i,q) (j,r) =
      (orders U V q * D * (orders U V r)ᴴ) i j * C q r := by
  simp [run,mul_apply,blockDiagonal_apply,Fintype.sum_prod_type,ite_mul,mul_ite,
    Finset.sum_mul,mul_right_comm,← mul_assoc]

theorem dephased (U V D : Mat N) :
    dephase (run U V D (ρ 1 0 0)) = run U V D (ρ 0 0 0) := by
  ext ⟨i,q⟩ ⟨j,r⟩
  fin_cases q <;> fin_cases r <;> simp [dephase,block,ρ_eq]

theorem branch (U V D : Mat N) (q : Bit) :
    (2:ℂ) • (dephase (run U V D (ρ 1 0 0))).submatrix (fun i => (i,q)) (fun i => (i,q)) =
      orders U V q * D * (orders U V q)ᴴ := by
  ext i j
  rw [dephased,Matrix.smul_apply,submatrix_apply,block]
  fin_cases q <;> simp [ρ_eq] <;> ring

def plus (D : Mat (N × Bit)) : ℝ := (ptraceA D * ρ 1 0 0).trace.re

theorem anticommuting :
    blockDiagonal (orders σx σz) = (σz * σx) ⊗ₖ σz := by
  ext ⟨i,q⟩ ⟨j,r⟩
  fin_cases i <;> fin_cases j <;> fin_cases q <;> fin_cases r <;>
    norm_num [blockDiagonal_apply,orders,σx,σz,mul_apply,Fin.sum_univ_two]

theorem output (D : Mat Bit) (ht : D.trace = 1) (x : ℝ) :
    ptraceA (run σx σz D (ρ x 0 0)) = ρ (-x) 0 0 := by
  have hu : (σz * σx)ᴴ * (σz * σx) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [σx,σz,mul_apply,Fin.sum_univ_two]
  rw [run,anticommuting,conjTranspose_kronecker,← mul_kronecker_mul,
    ← mul_kronecker_mul,ptraceA_kronecker,trace_mul_cycle,hu,one_mul,ht,one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ_eq,σz,mul_apply,Fin.sum_univ_two,neg_div]

theorem distinguish (D : Mat Bit) (ht : D.trace = 1) :
    plus (run σx σz D (ρ 1 0 0)) = 0 ∧
    plus (dephase (run σx σz D (ρ 1 0 0))) = 1/2 := by
  rw [dephased,plus,plus,output D ht,output D ht,born_rule,born_rule]
  norm_num

section Instruments

variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq M] [DecidableEq N]

/-- The first index labels the reported result. The second index is unobserved. -/
abbrev Device (A I N : Type*) := A → I → Mat N

def complete (K : Device A I N) :=
  (∑ p : A × I, (K p.1 p.2)ᴴ * K p.1 p.2) = 1

def after (D : Mat N) (U V : Mat N) (q : Bit) : Mat N :=
  (2:ℂ) • (dephase (run U V D (ρ 1 0 0))).submatrix (fun i => (i,q)) (fun i => (i,q))

def first (D : Mat N) (K : Device A I N) (L : Device B J N) (a : A) :=
  (∑ i, ∑ p : B × J, (after D (K a i) (L p.1 p.2) 0).trace).re

def secondOrder (D : Mat N) (K : Device A I N) (L : Device B J N) (b : B) :=
  (∑ j, ∑ p : A × I, (after D (K p.1 p.2) (L b j) 1).trace).re

omit [DecidableEq N] [Fintype B] in
theorem reverse (D : Mat N) (K : Device A I N) (L : Device B J N) (b : B) :
    secondOrder D K L b = first D L K b := by
  simp only [secondOrder,first,after,branch]
  rfl

omit [Fintype A] in
theorem earlier (D : Mat N) (K : Device A I N) {L : Device B J N}
    (hl : complete L) (a : A) : first D K L a = (step (K a) D).trace.re := by
  unfold first
  congr 1
  rw [step,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let X := K a i * D * (K a i)ᴴ
  let Y := fun p : B × J => L p.1 p.2
  have h : (step Y X).trace = X.trace := by
    rw [trace_step,show ∑ p, (Y p)ᴴ * Y p = 1 from hl,one_mul]
  refine Eq.trans ?_ h
  rw [step,trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [after,branch]
  simp [orders,Y,X,conjTranspose_mul,Matrix.mul_assoc]

def left (M : Type*) [DecidableEq M] (K : Device A I N) : Device A I (N × M) :=
  fun a i => K a i ⊗ₖ (1 : Mat M)

def right (N : Type*) [DecidableEq N] (L : Device B J M) : Device B J (N × M) :=
  fun b j => (1 : Mat N) ⊗ₖ L b j

theorem left_complete {K : Device A I N} (hk : complete K) :
    complete (left M K) := by
  simp only [complete,left,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,one_mul,← sum_kronecker]
  rw [show ∑ p : A × I, (K p.1 p.2)ᴴ * K p.1 p.2 = 1 from hk,one_kronecker_one]

theorem right_complete {L : Device B J M} (hl : complete L) :
    complete (right N L) := by
  have sumRight (X : B × J → Mat M) :
      ∑ p, (1 : Mat N) ⊗ₖ X p = (1 : Mat N) ⊗ₖ (∑ p, X p) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.sum_apply,Finset.mul_sum]
  simp only [complete,right,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,one_mul,sumRight]
  rw [show ∑ p : B × J, (L p.1 p.2)ᴴ * L p.1 p.2 = 1 from hl,one_kronecker_one]

def joint (D : Mat (N × M)) (K : Device A I N) (L : Device B J M) (a : A) (b : B) :=
  (step (fun p : I × J => K a p.1 ⊗ₖ L b p.2) D).trace

omit [Fintype A] in
theorem space_left (D : Mat (N × M)) (K : Device A I N) {L : Device B J M}
    (hl : complete L) (a : A) :
    (∑ b, joint D K L a b).re = (step (left M K a) D).trace.re := by
  rw [← earlier D _ (right_complete hl) a]
  simp only [first,after,branch,orders,Matrix.cons_val_zero,left,right,
    ← mul_kronecker_mul,one_mul,mul_one,joint,step,trace_sum,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Fintype B] in
theorem space_right (D : Mat (N × M)) {K : Device A I N} (hk : complete K)
    (L : Device B J M) (b : B) :
    (∑ a, joint D K L a b).re = (step (right N L b) D).trace.re := by
  rw [← earlier D _ (left_complete hk) b]
  simp only [first,after,branch,orders,Matrix.cons_val_zero,left,right,
    ← mul_kronecker_mul,one_mul,mul_one,joint,step,trace_sum,Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := Finset.univ (α := J)) (t := Finset.univ (α := A))]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end Instruments

end
end FromAxioms.QuantumOrder
