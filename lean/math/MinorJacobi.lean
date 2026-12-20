import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Differentiating a determinant of polynomials

Use column multilinearity and the adjugate identity without
inverting the matrix. In particular the result is available over
a commutative quotient with zero divisors.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Finset Matrix Polynomial

variable {n R : Type} [CommRing R] [Fintype n] [DecidableEq n]

theorem derivative_det (M : Matrix n n R[X]) :
    derivative M.det = ∑ i, (M.updateCol i (fun j => derivative (M j i))).det := by
  simp only [Matrix.det_apply',map_sum,derivative_intCast_mul,derivative_prod_finset,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro σ _
  congr 1
  conv_rhs => rw [← prod_erase_mul _ _ (mem_univ i)]
  rw [updateCol_self]
  congr 1
  exact prod_congr rfl fun j d => by simp [(mem_erase.mp d).1]

theorem column_sum (A M : Matrix n n R) :
    ∑ i, (M.updateCol i (A *ᵥ M.col i)).det = A.trace * M.det := by
  have t (i : n) : (M.updateCol i (A *ᵥ M.col i)).det = (M.adjugate * (A * M)) i i := by
    rw [← cramer_apply,cramer_eq_adjugate_mulVec]
    rfl
  simp_rw [t]
  change Matrix.trace (M.adjugate * (A * M)) = _
  rw [← Matrix.mul_assoc,trace_mul_cycle,mul_adjugate,Matrix.smul_mul,
    Matrix.one_mul,trace_smul,smul_eq_mul,mul_comm]

theorem jacobi (M B : Matrix n n R[X]) (p : R[X])
    (d : ∀ i j, p * derivative (M i j) = (B*M) i j) :
    p * derivative M.det = B.trace * M.det := by
  rw [derivative_det,mul_sum,← column_sum]
  apply sum_congr rfl
  intro i _
  rw [← det_updateCol_smul]
  have e : p • (fun j => derivative (M j i)) = B *ᵥ M.col i := by
    funext j
    exact d j i
  rw [e]

end
end Theory.MatrixOscillator.Minor
