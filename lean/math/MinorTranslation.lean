import math.MinorExchange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Scalar shifts of all principal minors

Shifting only the diagonal translates the characteristic polynomial.
Taylor coefficients give the full expansion without diagonalizing
the matrix. This works over polynomial coefficient rings as well.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Finset Matrix Polynomial

variable {N k : ℕ} {R : Type} [CommRing R]

def minor (A : Matrix (Fin N) (Fin N) R) (k : ℕ) :=
  ∑ s ∈ powersetCard k univ,
    (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det

def raw (N k : ℕ) := minor (matrix N) k

theorem signed (A : Matrix (Fin N) (Fin N) R) (h : k ≤ N) :
    A.charpoly.coeff (N-k) = (-1)^k * minor A k := by
  simpa only [Fintype.card_fin,minor] using
    Matrix.charpoly_coeff_eq_sum_minors A k (by simpa using h)

theorem maximal (A : Matrix (Fin N) (Fin N) R) : minor A N = A.det := by
  have e := signed A le_rfl
  rw [Nat.sub_self] at e
  rw [Matrix.det_eq_sign_charpoly_coeff,e,Fintype.card_fin,← mul_assoc,← mul_pow]
  simp

theorem shifted [IsDomain R] (A : Matrix (Fin N) (Fin N) R) (h : k ≤ N) (u : R) :
    minor (A - scalar (Fin N) u) k =
    ∑ r ∈ range (k+1), ((N-k+r).choose r : R) * minor A (k-r) * (-u)^r := by
  apply mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero : (1:R) ≠ 0)))
  have d : ((hasseDeriv (N-k)) A.charpoly).natDegree < k+1 := by
    apply lt_of_le_of_lt (natDegree_hasseDeriv_le _ _)
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
    omega
  rw [← signed _ h,charpoly_sub_scalar,← taylor_apply,taylor_coeff,
    eval_eq_sum_range' d,mul_sum]
  apply sum_congr rfl
  intro r hr
  have b := mem_range_succ_iff.mp hr
  rw [hasseDeriv_coeff,add_comm r,show N-k+r = N-(k-r) by omega,
    signed A (by omega : k-r ≤ N),neg_pow]
  have t : (N-(k-r)).choose (N-k) = (N-k+r).choose r := by
    rw [show N-(k-r) = N-k+r by omega]
    simpa using Nat.choose_symm (by omega : r ≤ N-k+r)
  rw [t,show N-(k-r) = N-k+r by omega,show (-1:R)^k = (-1)^(k-r)*(-1)^r by rw [← pow_add,Nat.sub_add_cancel b]]
  have e : (-1:R)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
  linear_combination -((↑((N-k+r).choose r):R) * ((-1)^ (k-r) * minor A (k-r)) * u^r) * e

variable [Algebra ℂ R]

def shift (F : Ring N →ₐ[ℂ] R) (u : R) : Ring N →ₐ[ℂ] R :=
  MvPolynomial.aeval (fun i => F (MvPolynomial.X i) - if i.1 = i.2 then u else 0)

theorem mapped (F : Ring N →ₐ[ℂ] R) (k : ℕ) :
    F (raw N k) = minor ((matrix N).map F) k := by
  rw [raw,minor,minor,map_sum]
  apply sum_congr rfl
  intro s _
  rw [AlgHom.map_det]
  rfl

theorem shifted_raw [IsDomain R] (F : Ring N →ₐ[ℂ] R) (u : R) (h : k ≤ N) :
    shift F u (raw N k) =
    ∑ r ∈ range (k+1), ((N-k+r).choose r : R) * F (raw N (k-r)) * (-u)^r := by
  have a : (matrix N).map (shift F u) = (matrix N).map F - scalar (Fin N) u := by
    ext i j
    simp [matrix,shift,scalar_apply,diagonal_apply]
  simp only [mapped,a,shifted _ h]

end
end Theory.MatrixOscillator.Minor
