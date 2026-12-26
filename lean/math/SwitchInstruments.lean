import math.PureSwitch

/-!
# Complete switched instruments and coarse outcomes on arbitrary inputs
-/
namespace Theory.OrderSwitch
open Matrix Composite Qubit Universal QuantumChannels
open scoped Kronecker ComplexOrder
noncomputable section

variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]

theorem sequential (K : I → Matrix N N ℂ) (L : J → Matrix N N ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1) :
    ∑ i, ∑ j, (L j * K i)ᴴ * (L j * K i) = 1 := by
  have e (i : I) : ∑ j, (L j * K i)ᴴ * (L j * K i) = (K i)ᴴ * K i := by
    simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc (L _)ᴴ,← Matrix.sum_mul,hl,Matrix.one_mul]
  simpa only [e] using hk

theorem complete (K : I → Matrix N N ℂ) (L : J → Matrix N N ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1) :
    ∑ p : I × J, (gate (K p.1) (L p.2))ᴴ * gate (K p.1) (L p.2) = 1 := by
  have e (b : Fin 2) : ∑ i, ∑ j, (branches (K i) (L j) b)ᴴ * branches (K i) (L j) b = 1 := by
    fin_cases b
    · exact sequential K L hk hl
    · rw [Finset.sum_comm]
      exact sequential L K hl hk
  rw [Fintype.sum_prod_type,← blockDiagonal_one (m := N) (o := Fin 2)]
  simp only [gate,blockDiagonal_conjTranspose,← blockDiagonal_mul]
  ext ⟨i,b⟩ ⟨j,d⟩
  by_cases p : b = d
  · simpa only [Matrix.sum_apply,blockDiagonal_apply',p,ite_true,Pi.one_apply] using
      congrArg (fun T : Matrix N N ℂ => T i j) (e b)
  · simp only [Matrix.sum_apply,blockDiagonal_apply',p,ite_false,Finset.sum_const_zero]

def block (D : Matrix (N × Fin 2) (N × Fin 2) ℂ) (b : Fin 2) :=
  D.submatrix (fun i => (i,b)) (fun i => (i,b))

omit [DecidableEq N] in
theorem branch_output (D : Matrix (N × Fin 2) (N × Fin 2) ℂ) (U V : Matrix N N ℂ)
    (b : Fin 2) :
    block (dephase (gate U V * D * (gate U V)ᴴ)) b =
      branches U V b * block D b * (branches U V b)ᴴ := by
  ext i j
  simp only [block,dephase,Matrix.submatrix_apply,blockDiagonal_apply_eq,
    gate,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply',
    conjTranspose_apply,apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def joint (D : Matrix (N × Fin 2) (N × Fin 2) ℂ) (U V : Matrix N N ℂ) (b : Fin 2) :=
  (block (dephase (gate U V * D * (gate U V)ᴴ)) b).trace

/-- A recorded outcome can collect any finite set of Kraus labels. Both
branch identities include the branch weight, so they also apply when that weight vanishes. -/
theorem coarse (D : Matrix (N × Fin 2) (N × Fin 2) ℂ)
    (K : I → Matrix N N ℂ) (L : J → Matrix N N ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1)
    (a : Finset I) (b : Finset J) :
    (∑ i ∈ a, ∑ j, joint D (K i) (L j) 0) =
      ∑ i ∈ a, (K i * block D 0 * (K i)ᴴ).trace ∧
    (∑ j ∈ b, ∑ i, joint D (K i) (L j) 1) =
      ∑ j ∈ b, (L j * block D 1 * (L j)ᴴ).trace := by
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Locc.trace_kraus_rect L (K i * block D 0 * (K i)ᴴ) hl]
    simp only [joint,branch_output]
    simp only [branches,ite_true,conjTranspose_mul,Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Locc.trace_kraus_rect K (L j * block D 1 * (L j)ᴴ) hk]
    simp only [joint,branch_output]
    simp only [branches,one_ne_zero,ite_false,conjTranspose_mul,Matrix.mul_assoc]

theorem branch_weights (D : Matrix (N × Fin 2) (N × Fin 2) ℂ)
    (K : I → Matrix N N ℂ) (L : J → Matrix N N ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1) :
    (∑ i, ∑ j, joint D (K i) (L j) 0) = (block D 0).trace ∧
    (∑ j, ∑ i, joint D (K i) (L j) 1) = (block D 1).trace := by
  obtain ⟨ha,hb⟩ := coarse D K L hk hl Finset.univ Finset.univ
  exact ⟨ha.trans (Locc.trace_kraus_rect K _ hk),hb.trans (Locc.trace_kraus_rect L _ hl)⟩

/-- The later intervention can even have a different outcome type. -/
theorem independent {I' J' : Type*} [Fintype I'] [Fintype J']
    (D : Matrix (N × Fin 2) (N × Fin 2) ℂ)
    (K : I → Matrix N N ℂ) (L : J → Matrix N N ℂ)
    (K' : I' → Matrix N N ℂ) (L' : J' → Matrix N N ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1)
    (hk' : ∑ i, (K' i)ᴴ * K' i = 1) (hl' : ∑ j, (L' j)ᴴ * L' j = 1)
    (a : Finset I) (b : Finset J) :
    (∑ i ∈ a, ∑ j, joint D (K i) (L j) 0) =
      (∑ i ∈ a, ∑ j, joint D (K i) (L' j) 0) ∧
    (∑ j ∈ b, ∑ i, joint D (K i) (L j) 1) =
      (∑ j ∈ b, ∑ i, joint D (K' i) (L j) 1) := by
  obtain ⟨ha,hb⟩ := coarse D K L hk hl a b
  exact ⟨ha.trans (coarse D K L' hk hl' a ∅).1.symm,
    hb.trans (coarse D K' L hk' hl ∅ b).2.symm⟩


end
end Theory.OrderSwitch
