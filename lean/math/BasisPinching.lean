import math.PinchingEntropy

/-!
# Rank-one projective decompositions with a second tensor factor

A basis is given by the columns of a unitary matrix. Compressing onto a
basis vector gives a positive, generally unnormalized matrix on the second
factor. The double pinching bound is an operator inequality.
-/
namespace Theory.BasisPinching
open Matrix Universal Measurement QuantumChannels Composite
open scoped Kronecker ComplexOrder ComplexConjugate
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (X Z : unitaryGroup A ℂ)

def col (i : A) (a : A) := X.val a i

def atom (i : A) := ketbra (col X i) (col X i)

def overlap (i j : A) := Complex.normSq (star (col X i) ⬝ᵥ col Z j)

theorem orthogonal (i j : A) :
    star (col X i) ⬝ᵥ col X j = if i = j then 1 else 0 := by
  have h : X.valᴴ * X.val = 1 := Unitary.coe_star_mul_self X
  simpa [dotProduct,col,Matrix.mul_apply,Matrix.one_apply] using congrArg (fun T => T i j) h

theorem complete : ∑ i, atom X i = 1 := by
  have h : X.val * X.valᴴ = 1 := Unitary.coe_mul_star_self X
  ext i j
  simpa [Matrix.sum_apply,atom,ketbra_apply,col,Matrix.mul_apply] using
    congrArg (fun T => T i j) h

theorem projective : Projective (atom X) where
  hermitian i := ketbra_conjTranspose _ _
  idem i := by rw [atom,ketbra_mul_ketbra,orthogonal,ite_eq_left rfl,one_smul]
  orthogonal i j h := by rw [atom,atom,ketbra_mul_ketbra,orthogonal,ite_eq_right h,zero_smul]
  complete := complete X

theorem tr_atom (i : A) : (atom X i).trace = 1 := by
  rw [atom,ketbra_trace,orthogonal,ite_eq_left rfl]

theorem sandwich (i j : A) :
    atom Z j * atom X i * atom Z j = overlap X Z i j • atom Z j := by
  simp only [atom,ketbra_mul_ketbra,Matrix.smul_mul,smul_smul,overlap]
  rw [star_dotProduct (col Z j),Complex.star_def,mul_comm (conj _),Complex.mul_conj]
  ext a b
  simp [Complex.real_smul]

theorem overlap_sum (j : A) : ∑ i, overlap X Z i j = 1 := by
  have e : atom Z j * (∑ i, atom X i) * atom Z j = atom Z j := by
    rw [complete,Matrix.mul_one,(projective Z).idem]
  rw [Matrix.mul_sum,Matrix.sum_mul] at e
  have q := congrArg (fun M : Matrix A A ℂ => M.trace.re) e
  simpa [sandwich,trace_sum,Complex.re_sum,trace_smul,tr_atom,Complex.real_smul] using q

section Max
variable [Nonempty A]

def maximum := (Finset.univ : Finset (A × A)).sup' Finset.univ_nonempty
  (fun ij => overlap X Z ij.1 ij.2)

theorem le_maximum (i j : A) : overlap X Z i j ≤ maximum X Z :=
  Finset.le_sup' (fun ij : A × A => overlap X Z ij.1 ij.2) (Finset.mem_univ (i,j))

theorem maximum_pos : 0 < maximum X Z := by
  obtain ⟨j⟩ := ‹Nonempty A›
  by_contra! hc
  have hs : (∑ i, overlap X Z i j) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => (le_maximum X Z i j).trans hc)
  rw [overlap_sum] at hs
  exact one_pos.not_ge hs

end Max

def liftA (B : Type*) [Fintype B] [DecidableEq B] (i : A) :=
  atom X i ⊗ₖ (1 : Matrix B B ℂ)

theorem lifted : Projective (liftA X B) where
  hermitian i := by
    unfold liftA
    change (_ ⊗ₖ _)ᴴ = _
    rw [conjTranspose_kronecker,conjTranspose_one,((projective X).hermitian i).eq]
  idem i := by rw [liftA,← mul_kronecker_mul,(projective X).idem,Matrix.one_mul]
  orthogonal i j h := by
    rw [liftA,liftA,← mul_kronecker_mul,(projective X).orthogonal i j h,zero_kronecker]
  complete := by simp only [liftA,← Composite.sum_kronecker,complete,one_kronecker_one]

def read (B : Type*) [DecidableEq B] (i : A) : Matrix B (A × B) ℂ :=
  Matrix.of fun b ab => if b = ab.2 then star (col X i ab.1) else 0

theorem read_tensor (i : A) (T : Matrix B B ℂ) :
    (read X B i)ᴴ * T * read X B i = atom X i ⊗ₖ T := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.mul_apply,conjTranspose_apply,read,atom,ketbra_apply,apply_ite (starRingEnd ℂ),ite_mul,mul_ite]
  ring

theorem read_projection (i : A) : (read X B i)ᴴ * read X B i = liftA X B i := by
  simpa [liftA] using read_tensor X i (1 : Matrix B B ℂ)

variable (ρ : Matrix (A × B) (A × B) ℂ)

def dephase := evolve (liftA X B) ρ

def block (i : A) := read X B i * ρ * (read X B i)ᴴ

theorem block_sum : ∑ i, block X ρ i = ptraceA ρ := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro T
  change (evolve (read X B) ρ * T).trace = _
  rw [pairing,pull]
  simp only [read_tensor,← Composite.sum_kronecker,complete,reduced_state]

theorem decompose : dephase X ρ = ∑ i, atom X i ⊗ₖ block X ρ i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← read_tensor,block,← read_projection,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem marginal : ptraceA (dephase X ρ) = ptraceA ρ := by
  rw [decompose,← block_sum X ρ]
  ext b d
  simp only [ptraceA_apply,Matrix.sum_apply,kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  change (atom X i).trace * _ = _
  rw [tr_atom,one_mul]

theorem twice : dephase Z (dephase X ρ) =
    ∑ j, ∑ i, overlap X Z i j • (atom Z j ⊗ₖ block X ρ i) := by
  change evolve (liftA Z B) (dephase X ρ) = _
  rw [decompose,evolve]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((lifted Z).hermitian j).eq,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [liftA,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    sandwich,Matrix.smul_kronecker]

theorem upper {c : ℝ} (hc : ∀ i j, overlap X Z i j ≤ c) (hp : ρ.PosSemidef) :
    ((1 : Matrix A A ℂ) ⊗ₖ (c • ptraceA ρ) - dephase Z (dephase X ρ)).PosSemidef := by
  have h : (1 : Matrix A A ℂ) ⊗ₖ (c • ptraceA ρ) =
      ∑ j, ∑ i, c • (atom Z j ⊗ₖ block X ρ i) := by
    rw [← complete Z,← block_sum X ρ,Composite.sum_kronecker]
    apply Finset.sum_congr rfl
    intro j _
    rw [kronecker_smul]
    ext ⟨a,b⟩ ⟨d,e⟩
    simp [Matrix.sum_apply,Finset.mul_sum,Complex.real_smul]
  rw [h,twice,← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun i _ => ?_
  rw [← sub_smul]
  exact ((ketbra_posSemidef (col Z j)).kronecker
    (hp.mul_mul_conjTranspose_same (read X B i))).smul (sub_nonneg.mpr (hc i j))

end
end Theory.BasisPinching
