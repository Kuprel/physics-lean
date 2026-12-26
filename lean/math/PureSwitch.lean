import math.QuantumChannels
import math.Measurement

/-!
# A coherent order control and two no-signalling statements

The target is the first factor. Each pair of local Kraus indices is kept
fixed across the two orders. Discarding coherence leaves ordinary sequential
experiments. A separate calculation treats operations on distinct factors.
-/
noncomputable section
namespace Theory.OrderSwitch
open Matrix Composite Qubit Universal QuantumChannels
open scoped Kronecker ComplexOrder

variable {N M I J : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  [Fintype I] [Fintype J]

def branches (U V : Matrix N N ℂ) (b : Fin 2) := if b = 0 then V * U else U * V
def gate (U V : Matrix N N ℂ) := blockDiagonal (branches U V)

theorem unitary {U V : Matrix N N ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (gate U V)ᴴ * gate U V = 1 := by
  rw [gate,blockDiagonal_conjTranspose,← blockDiagonal_mul]
  have e : (fun b => (branches U V b)ᴴ * branches U V b) = 1 := by
    funext b
    unfold branches
    split
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,one_mul,hu]; rfl
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,one_mul,hv]; rfl
  rw [e,blockDiagonal_one]

theorem pauli_switch : gate σx σz = (σz * σx) ⊗ₖ σz := by
  ext ⟨i,b⟩ ⟨j,c⟩
  fin_cases b <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [gate,branches,blockDiagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,σx,σz]

def control (D C : Matrix (Fin 2) (Fin 2) ℂ) :=
  ptraceA (gate σx σz * (D ⊗ₖ C) * (gate σx σz)ᴴ)

theorem control_flip (D C : Matrix (Fin 2) (Fin 2) ℂ) (ht : D.trace = 1) :
    control D C = σz * C * σz := by
  have he : (σz * σx)ᴴ * (σz * σx) = 1 := by
    rw [conjTranspose_mul,σx_conjTranspose,σz_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc σz,σz_mul_σz,one_mul,σx_mul_σx]
  rw [control,pauli_switch,conjTranspose_kronecker,← mul_kronecker_mul,
    ← mul_kronecker_mul,ptraceA_kronecker,trace_mul_cycle,he,one_mul,ht,one_smul,
    σz_conjTranspose]

/-- The minus outcome is certain for |+⟩ input, and has probability 1/2 for
the equal incoherent mixture. This is a statistical distinction. -/
theorem interference (D : Matrix (Fin 2) (Fin 2) ℂ) (ht : D.trace = 1) :
    control D (ρ 1 0 0) = ρ (-1) 0 0 ∧
    control D (ρ 0 0 0) = ρ 0 0 0 ∧
    (control D (ρ 1 0 0) * ρ (-1) 0 0).trace = 1 ∧
    (control D (ρ 0 0 0) * ρ (-1) 0 0).trace = 1/2 := by
  have flip (x : ℝ) : control D (ρ x 0 0) = ρ (-x) 0 0 := by
    rw [control_flip D _ ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ_eq,σz,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [flip,flip,neg_zero,born_rule,born_rule]
  norm_num

def dephase (X : Matrix (N × Fin 2) (N × Fin 2) ℂ) :=
  blockDiagonal (fun b => X.submatrix (fun i => (i,b)) (fun i => (i,b)))

theorem coherent_blocks (U V D : Matrix N N ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : N) (b c : Fin 2) :
    (gate U V * (D ⊗ₖ C) * (gate U V)ᴴ) (i,b) (j,c) =
      C b c * (branches U V b * D * (branches U V c)ᴴ) i j := by
  simp only [gate,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply',
    conjTranspose_apply,kroneckerMap_apply,apply_ite star,star_zero,ite_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem dephased (U V D : Matrix N N ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    dephase (gate U V * (D ⊗ₖ C) * (gate U V)ᴴ) =
      blockDiagonal (fun b => C b b • (branches U V b * D * (branches U V b)ᴴ)) := by
  unfold dephase
  congr 1
  funext b
  ext i j
  exact coherent_blocks U V D C i j b b

/-- The joint weight for two refined outcomes, including the control
probability. Coarse outcomes are finite sums of these entries. -/
def weight (U V D : Matrix N N ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) :=
  let X := dephase (gate U V * (D ⊗ₖ C) * (gate U V)ᴴ)
  (X.submatrix (fun i => (i,b)) (fun i => (i,b))).trace

theorem weight_eq (U V D : Matrix N N ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) :
    weight U V D C b = C b b * (branches U V b * D * (branches U V b)ᴴ).trace := by
  simp [weight,dephased,Matrix.trace,blockDiagonal_apply_eq,Finset.mul_sum]

theorem earlier (K : I → Matrix N N ℂ) (L : J → Matrix N N ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1)
    (D : Matrix N N ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ i, ∑ j, weight (K i) (L j) D C 0 = C 0 0 * (K i * D * (K i)ᴴ).trace) ∧
    (∀ j, ∑ i, weight (K i) (L j) D C 1 = C 1 1 * (L j * D * (L j)ᴴ).trace) := by
  constructor
  · intro i
    rw [← Locc.trace_kraus_rect L (K i * D * (K i)ᴴ) hl]
    simp only [weight_eq,branches,ite_true,conjTranspose_mul,Matrix.mul_assoc,Finset.mul_sum]
  · intro j
    rw [← Locc.trace_kraus_rect K (L j * D * (L j)ᴴ) hk]
    simp only [weight_eq,branches,one_ne_zero,ite_false,conjTranspose_mul,
      Matrix.mul_assoc,Finset.mul_sum]

/-- A nonselective operation on either factor preserves the other marginal,
including when the input is entangled. -/
theorem separate_labs (K : I → Matrix N N ℂ) (L : J → Matrix M M ℂ)
    (hk : ∑ i, (K i)ᴴ * K i = 1) (hl : ∑ j, (L j)ᴴ * L j = 1)
    (D : Matrix (N × M) (N × M) ℂ) :
    (∑ i, ptraceA ((K i ⊗ₖ (1 : Matrix M M ℂ)) * D * (K i ⊗ₖ (1 : Matrix M M ℂ))ᴴ)) =
      ptraceA D ∧
    (∑ j, ptraceB (((1 : Matrix N N ℂ) ⊗ₖ L j) * D * ((1 : Matrix N N ℂ) ⊗ₖ L j)ᴴ)) =
      ptraceB D := by
  refine ⟨no_signalling K hk D,?_⟩
  rw [Matrix.ext_iff_trace_mul_right]
  intro F
  let Jop j := (1 : Matrix N N ℂ) ⊗ₖ L j
  have e (j : J) : (ptraceB (Jop j * D * (Jop j)ᴴ) * F).trace =
      (D * (F ⊗ₖ ((L j)ᴴ * L j))).trace := by
    unfold Jop
    rw [← reduced_state_alice,conjTranspose_kronecker,conjTranspose_one,
      Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      trace_mul_cycle,← mul_kronecker_mul,Matrix.mul_one,trace_mul_comm]
  have hs : (∑ j, F ⊗ₖ ((L j)ᴴ * L j)) = F ⊗ₖ (∑ j, (L j)ᴴ * L j) := by
    ext a b; simp [Matrix.sum_apply,Finset.mul_sum]
  rw [Matrix.sum_mul,trace_sum]
  change ∑ j, (ptraceB (Jop j * D * (Jop j)ᴴ) * F).trace = _
  simp_rw [e]
  rw [← trace_sum,← Matrix.mul_sum,hs,hl]
  exact reduced_state_alice D F

end Theory.OrderSwitch
