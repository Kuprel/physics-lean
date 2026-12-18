import math.BellBasis
import math.FrameReadouts

/-!
# Teleportation with a reference of arbitrary finite size

The branch matrices are contractions of the Bell vectors, with no
postulated transmission law. Before receiving a label, even the joint
state of the reference and receiver is a product. After correction the
whole original joint matrix is recovered in each branch.
-/
namespace Theory.Teleport
noncomputable section
open Matrix WeylMatrices Composite QuantumChannels QuantumCode FrameTheory
open scoped Kronecker ComplexOrder

variable {n : ℕ} [NeZero n]

/-- The channel after summing over the Bell outcomes. -/
theorem forget (X : Square n) :
    evolve (transfer (n := n)) X = ((n : ℂ)⁻¹ * X.trace) • (1 : Square n) := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  calc
    _ = ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • evolve (op (n := n)) X := by
      rw [evolve,evolve,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [contraction,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.mul_smul,smul_smul]
      simp
    _ = _ := by rw [twirl,smul_smul]; congr 1; field_simp

theorem normalized (n : ℕ) [NeZero n] : ∑ j : Index n, (transfer j)ᴴ * transfer j = 1 := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e (j : Index n) : (transfer j)ᴴ * transfer j =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • (1 : Square n) := by
    rw [contraction,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      WeylMatrices.unitary,smul_smul]
    simp
  simp only [e,Finset.sum_const,Finset.card_univ,Index,Fintype.card_prod,ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul]
  field_simp
  exact one_smul _ _

/-- This is sharp for single-Kraus decompositions of this channel.
It does not assume that a competing decomposition uses Bell vectors. -/
theorem minimum (n : ℕ) [NeZero n] {κ : Type} [Fintype κ] (K : κ → Square n)
    (eq : ∀ X, evolve K X = evolve (transfer (n := n)) X) :
    Fintype.card (Index n) = n^2 ∧ n^2 ≤ Fintype.card κ := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := erase_lower (inv_ne_zero nz) K (fun X => (eq X).trans (forget X))
  simpa [Index,ZMod.card,sq] using h

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Joint" => Matrix (α × ZMod n) (α × ZMod n) ℂ

def output (j : Index n) (X : Joint) : Joint :=
  let T := (1 : Matrix α α ℂ) ⊗ₖ transfer j
  T * X * Tᴴ

def move (α : Type) [DecidableEq α] (j : Index n) :=
  (1 : Matrix α α ℂ) ⊗ₖ op j

theorem move_unitary (α : Type) [Fintype α] [DecidableEq α] (j : Index n) :
    (move α j)ᴴ * move α j = 1 := by
  rw [move,conjTranspose_kronecker,← mul_kronecker_mul,
    conjTranspose_one,Matrix.one_mul,WeylMatrices.unitary,one_kronecker_one]

theorem branch (j : Index n) (X : Joint) :
    output j X = ((n : ℂ)^2)⁻¹ • (move α j * X * (move α j)ᴴ) := by
  dsimp only [output,move]
  rw [contraction,kronecker_smul,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  simp [sq]

/-- Forgetting the label erases every correlation with the receiver. -/
theorem decouple (X : Joint) :
    ∑ j : Index n, output j X =
      ptraceB X ⊗ₖ ((n : ℂ)⁻¹ • (1 : Square n)) := by
  change evolve (fun j => (1 : Matrix α α ℂ) ⊗ₖ transfer j) X = _
  rw [← amplified]
  ext ⟨a,b⟩ ⟨c,d⟩
  change evolve (transfer (n := n)) (X.submatrix (Prod.mk a) (Prod.mk c)) b d = _
  rw [forget,kronecker_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  have tr : (X.submatrix (Prod.mk a) (Prod.mk c)).trace = ptraceB X a c := rfl
  rw [tr]
  ring

theorem weight (j : Index n) (X : Joint) :
    (output j X).trace = ((n : ℂ)^2)⁻¹ * X.trace := by
  rw [branch,trace_smul,trace_mul_cycle,move_unitary,Matrix.one_mul,smul_eq_mul]

/-- Inverting the known unitary recovers all the off-diagonal blocks
of the input, including those between different reference labels. -/
theorem correction (j : Index n) (X : Joint) :
    (move α j)ᴴ * ((n : ℂ)^2 • output j X) * move α j = X := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [branch,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ nz),one_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,move_unitary,Matrix.one_mul,
    Matrix.mul_assoc,move_unitary,Matrix.mul_one]

/-- The exact protocol theorem for a joint frame law. The correction
recovers every input probability, even for entangled input laws. -/
theorem teleportation {p : ListSpace (α × ZMod n)} (hp : Law p) :
    let X := decode _ p
    Measurement.Projective (fun j : Index n => Universal.ketbra (bell j) (bell j)) ∧
    (∑ j : Index n, (transfer j)ᴴ * transfer j = 1) ∧
    (∀ j : Index n, (output j X).trace = ((n : ℂ)^2)⁻¹) ∧
    (∑ j : Index n, output j X = ptraceB X ⊗ₖ ((n : ℂ)⁻¹ • (1 : Square n))) ∧
    ∀ j : Index n, table _ ((move α j)ᴴ * ((n : ℂ)^2 • output j X) * move α j) = p := by
  obtain ⟨hx,hp'⟩ := law_coordinates hp
  refine ⟨projective _,normalized _,fun j => ?_,decouple _,fun j => ?_⟩
  · rw [weight,hx.2,mul_one]
  · rw [correction]; exact hp'

end
end Theory.Teleport
