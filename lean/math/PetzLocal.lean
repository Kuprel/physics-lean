import math.PetzMarginal
import math.CodeRecovery

/-!
# Recovery acting on only the second register

Tensoring a channel and its reference with the identity on a spectator
tensors each Petz operator with the identity. A trace argument shows
that completing the local operation adds zero on the state being recovered.
-/
namespace Theory.Petz
open Matrix QuantumChannels RelativeEntropy Composite QuantumCode ScaledEntropy
open scoped ComplexOrder Kronecker
noncomputable section

variable {A n m ι : Type*} [Fintype A] [DecidableEq A] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype ι] {K : ι → Matrix m n ℂ}

def extend (A : Type*) [DecidableEq A] (K : ι → Matrix m n ℂ) (i : ι) :=
  (1 : Matrix A A ℂ) ⊗ₖ K i

omit [Fintype A] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem tensor_sum (X : ι → Matrix m n ℂ) :
    (∑ i, (1 : Matrix A A ℂ) ⊗ₖ X i) = (1 : Matrix A A ℂ) ⊗ₖ (∑ i, X i) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

omit [DecidableEq m] [Fintype n] in
theorem extend_sum (A : Type*) [Fintype A] [DecidableEq A] (hk : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (extend A K i)ᴴ * extend A K i = 1 := by
  simp only [extend,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,tensor_sum,hk,one_kronecker_one]

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
theorem extend_tensor (K : ι → Matrix m n ℂ) (T : Matrix n n ℂ) :
    evolve (extend A K) ((1 : Matrix A A ℂ) ⊗ₖ T) = (1 : Matrix A A ℂ) ⊗ₖ evolve K T := by
  simp only [evolve,extend,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,tensor_sum]

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
theorem extend_marginal (K : ι → Matrix m n ℂ) (X : Matrix (A × n) (A × n) ℂ) :
    ptraceA (evolve (extend A K) X) = evolve K (ptraceA X) := by
  have e : ptraceA X = ∑ i, X.submatrix (Prod.mk i) (Prod.mk i) := by
    ext a b
    rw [ptraceA_apply,Matrix.sum_apply]
    rfl
  change ptraceA (evolve _ X) = operation K (ptraceA X)
  rw [e,map_sum]
  unfold extend
  rw [← amplified]
  ext a b
  rw [ptraceA_apply,Matrix.sum_apply]
  rfl

theorem extend_operators (K : ι → Matrix m n ℂ) {σ : Matrix n n ℂ} (hq : σ.PosSemidef) :
    operators (extend A K) ((1 : Matrix A A ℂ) ⊗ₖ σ) = extend A (operators K σ) := by
  funext i
  rw [operators,extend_tensor,root,inverseRoot,one_tensor_cfc hq,one_tensor_cfc (evolve_pos K hq)]
  unfold extend
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]
  rfl

theorem local_recovery (hk : ∑ i, (K i)ᴴ * K i = 1) (a : n)
    {σ : Matrix n n ℂ} (hq : σ.PosSemidef)
    {ρ : Matrix (A × n) (A × n) ℂ} (hp : ρ.PosSemidef)
    (hs : Supported ρ ((1 : Matrix A A ℂ) ⊗ₖ σ))
    (he : relativeEntropy (evolve (extend A K) ρ) ((1 : Matrix A A ℂ) ⊗ₖ evolve K σ) =
      relativeEntropy ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    amplify (operation (completed K σ a)) (evolve (extend A K) ρ) = ρ := by
  rw [← extend_tensor] at he
  have h := recover_of_eq (extend_sum A hk) hp (PosSemidef.one.kronecker hq) hs he
  rw [← evolve_operators,extend_operators K hq] at h
  let T := evolve (extend A K) ρ
  let F := extend A (fill a (evolve K σ))
  let L := extend A (completed K σ a)
  have e : evolve L T = ρ + evolve F T := by
    rw [evolve,Fintype.sum_sum_type]
    exact congrArg (fun X => X + evolve F T) h
  have t : (evolve L T).trace = ρ.trace := by
    rw [evolve,trace_sum,Locc.trace_kraus_rect L T (extend_sum A (completed_sum K hq a))]
    unfold T
    rw [evolve,trace_sum,Locc.trace_kraus_rect _ _ (extend_sum A hk)]
  rw [e,trace_add,add_eq_left] at t
  have z := (evolve_pos F (evolve_pos (extend A K) hp)).trace_eq_zero_iff.mp t
  rw [amplified]
  exact e.trans ((congrArg (ρ + ·) z).trans (add_zero ρ))

end
end Theory.Petz
