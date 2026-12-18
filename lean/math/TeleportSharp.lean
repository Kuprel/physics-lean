import math.TeleportWeights

/-!
# Attaining the communication and entropy bounds

The specific Bell protocol belongs to the general class of hidden
encodings with exact average decoding. It attains both lower bounds
in every positive dimension.
-/
namespace Theory.Teleport
noncomputable section
open Matrix WeylMatrices QuantumChannels QuantumCode FrameTheory KadisonWigner
open scoped ComplexOrder

variable {n : ℕ} [NeZero n]

def encode (j : Index n) := conjugate (transfer j)
def decodeLabel (j : Index n) := conjugate (op j)ᴴ

theorem hidden_bell (n : ℕ) [NeZero n] :
    Hidden (encode (n := n)) decodeLabel := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨fun j => Choi.kraus_positive _,fun j => conjugate_channel ?_,
    (n : ℂ)⁻¹ • (1 : Square n),⟨?_,?_⟩,fun X hx => ?_⟩
  · rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (WeylMatrices.unitary j)
  · exact PosSemidef.one.smul (by positivity : 0 ≤ (n : ℂ)⁻¹)
  · rw [trace_smul,trace_one,ZMod.card,smul_eq_mul,inv_mul_cancel₀ nz]
  · simp only [encode,conjugate_apply,conjN_apply]
    change evolve (transfer (n := n)) X = _
    rw [forget,hx.2,mul_one]

theorem exact_bell (n : ℕ) [NeZero n] :
    Exact (encode (n := n)) decodeLabel := by
  intro X _
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have eq (j : Index n) : decodeLabel j (encode j X) = ((n : ℂ)^2)⁻¹ • X := by
    rw [encode,decodeLabel,conjugate_apply,conjugate_apply,contraction,conjN_apply _ X,
      conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,conjN_apply,Matrix.mul_smul,Matrix.smul_mul,
      ← conjN_apply (op j) X,← conjN_apply,conjN_inv (WeylMatrices.unitary j)]
    simp [sq]
  simp only [eq,Finset.sum_const,Finset.card_univ,Index,Fintype.card_prod,ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul,← sq,
    mul_inv_cancel₀ (pow_ne_zero _ nz),one_smul]

theorem sharp (n : ℕ) [NeZero n] :
    Hidden (encode (n := n)) decodeLabel ∧ Exact (encode (n := n)) decodeLabel ∧
    Fintype.card (Index n) = n^2 ∧
    Shannon.shannon 1 (message (encode (n := n)) decodeLabel) = 2 * Real.log n := by
  have card : Fintype.card (Index n) = Fintype.card (ZMod n)^2 := by
    simp [Index,sq]
  have h := hidden_bell n
  have e := exact_bell n
  have uniform := optimal_uniform h e card
  have s := (distribution h e).1
  simp only [ZMod.card] at uniform card
  refine ⟨h,e,card,?_⟩
  have eq (j : Index n) : Real.log (message encode decodeLabel j) = -(2 * Real.log n) := by
    rw [uniform,Real.log_inv,Real.log_pow]
    norm_num
  unfold Shannon.shannon
  simp_rw [eq,← Finset.sum_mul,s]
  ring

/-- Exact average decoding on the input alone forces the corrected
branch to preserve all coherences with an arbitrary reference. -/
theorem branch_reference {ι β κ α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype β] [Fintype κ]
    {send : κ → Choi.Map ι β} {recover : κ → Choi.Map β ι}
    (h : Hidden send recover) (he : Exact send recover) (j : κ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    amplify (recover j) (amplify (send j) X) = (message send recover j : ℂ) • X := by
  have eq := ((distribution h he).2 j).2.2.2
  ext ⟨a,b⟩ ⟨c,d⟩
  change recover j (send j (X.submatrix (Prod.mk a) (Prod.mk c))) b d = _
  rw [eq]
  rfl

end
end Theory.Teleport
