import FromAxioms.QuantumField

/-!
# The positive square root of the stiffness matrix in normal modes
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField Matrix
open scoped MatrixOrder

variable {M : Type*} [Fintype M] [DecidableEq M]
variable (O : Matrix M M ℝ) (ω : M → ℝ)

def spectral (w : M → ℝ) := O * diagonal w * Oᵀ

theorem spectral_entry (x y : M) :
    spectral O ω x y = ∑ k, O x k * ω k * O y k := by
  rw [spectral,mul_apply]
  simp only [mul_diagonal,transpose_apply]

theorem spectral_mul (hO : Oᵀ * O = 1) (u v : M → ℝ) :
    spectral O u * spectral O v = spectral O (fun k => u k * v k) := by
  unfold spectral
  rw [← diagonal_mul_diagonal,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc (O * diagonal u) Oᵀ,hO,mul_one]

theorem root_formula (K : Matrix M M ℝ) (hO : Oᵀ * O = 1) (hw : ∀ k, 0 < ω k)
    (hk : K = O * diagonal (fun k => ω k ^ 2) * Oᵀ) :
    CFC.sqrt K = spectral O ω := by
  apply CFC.sqrt_unique
  · rw [spectral_mul O hO, hk]
    simp [spectral,sq]
  · apply Matrix.nonneg_iff_posSemidef.mpr
    have h := (posSemidef_diagonal_iff.mpr (fun k => (hw k).le)).mul_mul_conjTranspose_same O
    simpa [spectral] using h

theorem inverse_root_formula (K : Matrix M M ℝ) (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1)
    (hw : ∀ k, 0 < ω k) (hk : K = O * diagonal (fun k => ω k ^ 2) * Oᵀ) :
    (CFC.sqrt K)⁻¹ = spectral O (fun k => (ω k)⁻¹) := by
  rw [root_formula O ω K hO hw hk]
  apply inv_eq_right_inv
  rw [spectral_mul O hO]
  simp [spectral,fun k => (hw k).ne',diagonal_one,hO']


end
end FromAxioms.FreeField
