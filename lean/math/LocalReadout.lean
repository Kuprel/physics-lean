import math.WightmanSchwartz
import math.Composite

/-!
# Local operations and conditional states

The field argument uses locality of adjacent insertions in the Wightman
distributions. It works on the reconstructed common domain and needs no
boundedness of the fields. The finite example conditions on a single
outcome, which is a different operation from discarding the record.
-/
namespace Theory.LocalReadout
open WightmanDomain WightmanSchwartz GramCompletion Matrix Composite
open scoped Kronecker ComplexOrder
noncomputable section

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι]

/-- The adjoint factors can be given separately, as on an invariant domain.
Only completeness and commutation with the right factors enter the proof. -/
theorem fixed (K L : ι → R) (complete : ∑ i, L i * K i = 1)
    (Y : R) (locality : ∀ i, Commute (K i) Y) :
    ∑ i, L i * Y * K i = Y := by
  calc
    _ = ∑ i, L i * K i * Y := Finset.sum_congr rfl fun i _ => by
      rw [mul_assoc,← (locality i).eq,← mul_assoc]
    _ = _ := by rw [← Finset.sum_mul,complete,one_mul]

theorem kraus {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K : ι → Matrix A A ℂ) (hc : ∑ i, (K i)ᴴ * K i = 1) (Y : Matrix B B ℂ) :
    let W := fun i => K i ⊗ₖ (1 : Matrix B B ℂ)
    let Z := (1 : Matrix A A ℂ) ⊗ₖ Y
    ∑ i, (W i)ᴴ * Z * W i = Z := by
  intro W Z
  apply fixed W (fun i => (W i)ᴴ) _ Z (fun i => spacelike_commute (K i) Y)
  simp only [W,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul, ← Composite.sum_kronecker, hc, one_kronecker_one]

section Fields
variable {w : Moments Test} (M : Model w.core)

def region (S : Set Test) : Subalgebra ℂ (Module.End ℂ (domain M)) :=
  Algebra.adjoin ℂ (WightmanDomain.field M '' S)

private theorem extend {S : Set Test} {Y : Module.End ℂ (domain M)}
    (h : ∀ f ∈ S, Commute (WightmanDomain.field M f) Y)
    {X : Module.End ℂ (domain M)} (hx : X ∈ region M S) : Commute X Y := by
  unfold region at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨f,hf,rfl⟩ := hz
    exact h f hf
  | algebraMap c => exact Algebra.commutes c _
  | add x y _ _ h₁ h₂ => exact h₁.add_left h₂
  | mul x y _ _ h₁ h₂ => exact h₁.mul_left h₂

variable {S T : Set Test} (h : Distributions w) (sep : ∀ f ∈ S, ∀ g ∈ T, Separated f g)
include h sep

theorem commute {X Y : Module.End ℂ (domain M)} (hx : X ∈ region M S) (hy : Y ∈ region M T) :
    Commute X Y :=
  extend M (fun f hf => (extend M (fun g hg =>
    (WightmanSchwartz.locality h M f g (sep f hf g hg)).symm) hy).symm) hx

theorem no_signal (K L : ι → Module.End ℂ (domain M)) (hk : ∀ i, K i ∈ region M S)
    (hc : ∑ i, L i * K i = 1) {Y : Module.End ℂ (domain M)} (hy : Y ∈ region M T) :
    ∑ i, L i * Y * K i = Y := fixed K L hc Y fun i => commute M h sep (hk i) hy

end Fields

abbrev Bit := Fin 2

def pair : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  diagonal fun x => if x.1 = x.2 then 1/2 else 0

def test (i : Bit) : Matrix Bit Bit ℂ := single i i 1

def branch (i : Bit) :=
  let W := test i ⊗ₖ (1 : Matrix Bit Bit ℂ)
  ptraceA (W * pair * Wᴴ)

theorem complete : ∑ i, (test i)ᴴ * test i = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [test, Matrix.sum_apply, Fin.sum_univ_two,
    Matrix.mul_apply,single_apply,Matrix.one_apply]

theorem selected :
    pair.PosSemidef ∧ pair.trace = 1 ∧
    (branch 0).trace = 1/2 ∧ (2:ℂ) • branch 0 ≠ ptraceA pair ∧
    ∑ i, branch i = ptraceA pair := by
  refine ⟨PosSemidef.diagonal (fun x => by split <;> norm_num [Complex.nonneg_iff]), ?_, ?_, ?_,
    no_signalling test complete pair⟩
  · norm_num [pair,trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two]
  · norm_num [branch,pair,test,trace,ptraceA_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,single_apply,Matrix.one_apply,diagonal_apply]
  · intro he
    have e := congrArg (fun N : Matrix Bit Bit ℂ => N 1 1) he
    norm_num [branch,pair,test,ptraceA_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,single_apply,Matrix.one_apply,diagonal_apply] at e

end
end Theory.LocalReadout
