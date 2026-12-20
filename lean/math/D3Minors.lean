import math.D3Elementary
import math.D3Survival
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The matrix operator for a projected one-brane state

The kth sum of principal minors of the traceless matrix is defined
using the generic matrix entries. Its brane partner is the projected
single column with the specified factorial normalization. At k=N
the operator is the determinant itself.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MvPolynomial Finset
variable {N k : ℕ}

def minors {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) (k : ℕ) :=
  ∑ s ∈ powersetCard k univ,
    (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det

theorem read_minors (A : Mat N) (k : ℕ) :
    read A (minors (generic N) k) = minors A k := by
  rw [minors,minors,map_sum]
  apply sum_congr rfl
  intro s _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [generic,read_X]

theorem signed_minors (A : Mat N) (h : k ≤ N) :
    A.charpoly.coeff (N-k) = (-1:ℂ)^k * minors A k := by
  simpa only [Fintype.card_fin,minors] using
    Matrix.charpoly_coeff_eq_sum_minors A k (by simpa using h)

theorem class_minors (h : k ≤ N) : ClassFunction (minors (generic N) k) := by
  intro A B C left _
  rw [read_minors,read_minors]
  apply mul_left_cancel₀ (by exact pow_ne_zero k (by norm_num : (-1:ℂ) ≠ 0))
  rw [← signed_minors _ h,← signed_minors _ h,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,
    left,Matrix.one_mul]

theorem restrict_minors (N k : ℕ) : restrict (minors (generic N) k) = esymm (Fin N) ℂ k := by
  apply MvPolynomial.funext
  intro x
  rw [restrict_eval,read_minors,minors,esymm,map_sum]
  apply sum_congr rfl
  intro s _
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective,Matrix.det_diagonal,map_prod]
  simp only [Function.comp_apply,eval_X]
  exact Finset.prod_coe_sort s x

theorem maximal_minor (A : Mat N) : minors A N = A.det := by
  have d := signed_minors A le_rfl
  rw [Nat.sub_self] at d
  rw [Matrix.det_eq_sign_charpoly_coeff,d,Fintype.card_fin,← mul_assoc,← mul_pow]
  simp

variable [NeZero N]

def columnOperator (N k : ℕ) [NeZero N] (h : k ≤ N) : singlets N :=
  ⟨center N (minors (generic N) k),center_mem (class_minors h)⟩

def boundary (N k : ℕ) [NeZero N] (h : k ≤ N) :=
  matrixVector N (columnOperator N k h)

theorem read_column (h : k ≤ N) (A : Mat N) :
    read A (columnOperator N k h).val = minors (MatrixOscillator.remove A) k := by
  rw [columnOperator]
  exact (read_center _ _).trans (read_minors _ _)

theorem read_maximal (A : Mat N) :
    read A (columnOperator N N le_rfl).val = (MatrixOscillator.remove A).det :=
  (read_column le_rfl A).trans (maximal_minor _)

theorem image_column (h : k ≤ N) :
    transform N (Sea.remove N (signal N (columnTable N k h))) = boundary N k h := by
  apply subtract (class_minors h)
  rw [elementary,radial,restrict_minors]

theorem boundary_norm (h : k ≤ N) :
    ‖boundary N k h‖^2 = retained N k * N.descFactorial k := by
  rw [← image_column,(transform N).norm_map,projected_norm]

end
end Theory.Giant.Sea
