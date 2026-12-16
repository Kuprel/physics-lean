import FromAxioms.EntropyContinuity
import FromAxioms.Entanglement

/-!
# Mixing positive matrices

An eigenbasis of the sum gives the lower bound. For the upper bound,
concatenate two amplitude matrices into one purification. Reading the
purifying system in its label basis gives exactly the two input spectra.
-/

namespace FromAxioms.EntropyMixing

open Matrix Real Shannon Composite Universal Entanglement EntropySplitting TraceDistance
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

theorem le_entropy_sum (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    vonNeumann 1 ρ + vonNeumann 1 σ - negMulLog ρ.trace.re - negMulLog σ.trace.re +
      negMulLog (ρ.trace.re + σ.trace.re) ≤ vonNeumann 1 (ρ + σ) := by
  let U := (hρ.add hσ).isHermitian.eigenvectorUnitary
  have h := le_entropy_add (read_nonneg hρ U) (read_nonneg hσ U) (read_sum U ρ) (read_sum U σ)
  have he : readIn U ρ + readIn U σ = readIn U (ρ + σ) := by
    funext i
    simp [readIn, mul_add, add_mul]
  rw [he, entropy_read_eigen (hρ.add hσ)] at h
  have ha : vonNeumann 1 ρ ≤ shannon 1 (readIn U ρ) := vonNeumann_le_diag_basis 1 zero_lt_one hρ U
  have hb : vonNeumann 1 σ ≤ shannon 1 (readIn U σ) := vonNeumann_le_diag_basis 1 zero_lt_one hσ U
  linarith

private theorem amplitude (h : ρ.PosSemidef) :
    ∃ M : Matrix n n ℂ, M * Mᴴ = ρ ∧
      shannon 1 (fun i => ((Mᴴ * M) i i).re) = vonNeumann 1 ρ := by
  let U := (h.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have he := CFC.sqrt_mul_sqrt_self ρ h.nonneg
  refine ⟨CFC.sqrt ρ * U, ?_, ?_⟩
  · rw [conjTranspose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ U, hu, mul_one, he]
  · rw [conjTranspose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ (CFC.sqrt ρ) (CFC.sqrt ρ), he]
    exact entropy_read_eigen h

theorem entropy_sum_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    vonNeumann 1 (ρ + σ) ≤ vonNeumann 1 ρ + vonNeumann 1 σ := by
  obtain ⟨M, hm, em⟩ := amplitude hρ
  obtain ⟨N, hn, en⟩ := amplitude hσ
  let W := fromCols M N
  let ψ : n × (n ⊕ n) → ℂ := fun x => W x.1 x.2
  have left : ptraceB (ketbra ψ ψ) = W * Wᴴ := by
    ext i j
    simp [ψ, Matrix.mul_apply, ptraceB_apply, ketbra_apply]
  have right : (ptraceA (ketbra ψ ψ))ᵀ = Wᴴ * W := by
    ext i j
    simp [ψ, Matrix.mul_apply, ptraceA_apply, ketbra_apply, mul_comm]
  unfold W at left right
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hm, hn] at left
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols] at right
  rw [← left, pure_reduced_entropy, ← em, ← en]
  refine (vonNeumann_le_diag 1 zero_lt_one
    (ptraceA_posSemidef (ketbra_posSemidef ψ))).trans_eq ?_
  have he (i : n ⊕ n) := congrArg (fun X : Matrix (n ⊕ n) (n ⊕ n) ℂ => X i i) right
  simp only [transpose_apply] at he
  simp only [entropy_sum, Fintype.sum_sum_type, he, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

/-- Rescaling a state of trace one contributes the entropy of the
scalar weight. Reading first in each eigenbasis avoids choosing an
ordering for the rescaled eigenvalues. -/
theorem entropy_smul (hρ : ρ.PosSemidef) (ha : ρ.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    vonNeumann 1 (t • ρ) = negMulLog t + t * vonNeumann 1 ρ := by
  have he (U : Matrix.unitaryGroup n ℂ) :
      shannon 1 (readIn U (t • ρ)) = negMulLog t + t * shannon 1 (readIn U ρ) := by
    rw [← entropy_scale t (EntropyContinuity.read_one U ha)]
    congr 1
    funext i
    simp [readIn]
  have hs := hρ.smul ht
  apply le_antisymm
  · refine (vonNeumann_le_diag_basis 1 zero_lt_one hs hρ.isHermitian.eigenvectorUnitary).trans_eq ?_
    change shannon 1 (readIn hρ.isHermitian.eigenvectorUnitary (t • ρ)) = _
    rw [he, entropy_read_eigen hρ]
  · let U := hs.isHermitian.eigenvectorUnitary
    have hv : vonNeumann 1 ρ ≤ shannon 1 (readIn U ρ) := vonNeumann_le_diag_basis 1 zero_lt_one hρ U
    rw [← entropy_read_eigen hs, he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hv ht) _

end
end FromAxioms.EntropyMixing
