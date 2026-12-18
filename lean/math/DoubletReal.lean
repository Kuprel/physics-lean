import math.DoubletZero

/-!
# The real structure for one Weyl doublet

Each two-component factor has an antilinear map squaring to minus the
identity. Their product on the twisted spinor squares to the identity,
commutes with the Clifford matrices and intertwines the gauge action.
-/
namespace Theory.Doublet
open FrameCalculus Matrix
open QEDLoop (γ)
open scoped ComplexConjugate
noncomputable section
variable {m n k : Type*}

def bar (A : Matrix m n ℂ) := Aᴴᵀ
theorem bar_entry (A : Matrix m n ℂ) (i j) : bar A i j = conj (A i j) := rfl
theorem bar_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    bar (A*B) = bar A * bar B := by simp [bar]
@[simp] theorem bar_bar (A : Matrix m n ℂ) : bar (bar A) = A := by
  ext i j
  rw [bar_entry,bar_entry,starRingEnd_self_apply]

def J : Two := !![0,1;-1,0]
def B : M := !![0,1,0,0;-1,0,0,0;0,0,0,-1;0,0,1,0]

theorem J_real : bar J = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar_entry,J]
theorem B_real : bar B = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar_entry,B]
theorem J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]
theorem B_sq : B * B = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B]

theorem pseudoreal {U : Two} (h : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    J * bar U = U * J := by
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp h
  have he := Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp hu)
  rw [Matrix.inv_def,hd,Ring.inverse_one,one_smul,Matrix.star_eq_conjTranspose,
    adjugate_fin_two] at he
  rw [bar,← he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_two]

theorem intertwine (i : I₄) : B * bar (γ i) = γ i * B := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [B,bar_entry,γ,QEDLoop.factor,Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,
      Matrix.mul_apply,Fin.sum_univ_four]

def realForm (v : V) := -(B * bar v * J)

theorem anti_linear (z : ℂ) (v : V) : realForm (z • v) = conj z • realForm v := by
  have e : bar (z • v) = conj z • bar v := by
    ext i j
    simp [bar_entry]
  rw [realForm,realForm,e,Matrix.mul_smul,Matrix.smul_mul,smul_neg]

theorem involution (v : V) : realForm (realForm v) = v := by
  have e (w : V) : bar (-w) = -bar w := by simp [bar]
  rw [realForm,realForm,e,bar_mul,bar_mul,J_real,B_real,bar_bar,Matrix.mul_neg,
    Matrix.neg_mul,neg_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,B_sq,
    Matrix.neg_mul,Matrix.one_mul,Matrix.mul_assoc,J_sq,Matrix.mul_neg,Matrix.mul_one,neg_neg]

theorem real_gauge {U : Two} (h : U ∈ specialUnitaryGroup (Fin 2) ℂ) (v : V) :
    realForm (v * U) = realForm v * U := by
  have e : bar U * J = J * U := by
    have he := congrArg bar (pseudoreal h)
    rw [bar_mul,bar_mul,J_real,bar_bar] at he
    exact he.symm
  rw [realForm,realForm,bar_mul,Matrix.neg_mul,← Matrix.mul_assoc,Matrix.mul_assoc,
    e,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

theorem real_gamma (i : I₄) (v : V) :
    realForm (γ i * v) = γ i * realForm v := by
  rw [realForm,realForm,bar_mul,← Matrix.mul_assoc,intertwine,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_neg,Matrix.mul_assoc]

theorem seed_real : realForm seed = seed := by
  have he : bar seed = seed := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bar_entry,seed]
  rw [realForm,he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B,J,seed]

end
end Theory.Doublet
