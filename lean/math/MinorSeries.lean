import math.MinorJacobi
import math.MinorTranslation

/-!
# A differential equation for the sequence of principal minors

Suppose A² = -t A with t equal to the trace. For d(x) = det(1+x A),
the column formula gives (1-tx)d' = t d. The polynomial identity
determines each coefficient even when t is nilpotent.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Matrix Polynomial

variable {N : ℕ} {R : Type} [CommRing R]

def generating (A : Matrix (Fin N) (Fin N) R) :=
  Matrix.det (1 + (X : R[X]) • A.map C)

theorem generating_coeff (A : Matrix (Fin N) (Fin N) R) (k : ℕ) :
    (generating A).coeff k = minor A k :=
  Matrix.coeff_det_one_add_X_smul_eq_sum_minors A k

theorem equation (A : Matrix (Fin N) (Fin N) R) (t : R)
    (h : A*A = (-t) • A) (b : A.trace = t) :
    (1-C t * X) * derivative (generating A) = C t * generating A := by
  let B := A.map C
  have r : B*B = (-C t) • B := by
    rw [show B = C.mapMatrix A by rfl,← map_mul,h,RingHom.mapMatrix_apply,
      Matrix.map_smul' _ _ _ (map_mul C),map_neg]
    rfl
  have s : B.trace = C t := by rw [← b,AddMonoidHom.map_trace]
  conv_rhs => rw [← s]
  refine jacobi (1 + (X:R[X]) • B) B (1-C t * X) ?_
  intro i j
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,r,smul_smul]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,B,
    Matrix.map_apply,map_add,derivative_mul,derivative_X,derivative_C,mul_zero,add_zero,one_mul]
  split <;> simp <;> ring

theorem recursion {d : R[X]} {t : R}
    (h : (1-C t * X)*derivative d = C t * d) (k : ℕ) :
    ((k:R)+1) * d.coeff (k+1) = ((k:R)+1) * (t * d.coeff k) := by
  rw [sub_mul,one_mul,mul_assoc,sub_eq_iff_eq_add] at h
  have s := congrArg (fun p : R[X] => p.coeff k) h
  simp only [coeff_derivative,coeff_add,coeff_C_mul] at s
  cases k with
  | zero => simpa using s
  | succ k =>
    rw [coeff_X_mul,coeff_derivative] at s
    rw [mul_comm,s,Nat.cast_succ]
    ring

theorem minor_trace [Algebra ℂ R] (A : Matrix (Fin N) (Fin N) R) (t : R)
    (h : A*A = (-t) • A) (b : A.trace = t) (k : ℕ) : minor A k = t^k := by
  induction k with
  | zero =>
    rw [← generating_coeff,coeff_zero_eq_eval_zero,generating,eval_det]
    simp
  | succ k ih =>
    have e := recursion (equation A t h b) k
    rw [generating_coeff,generating_coeff,ih,mul_comm t,← pow_succ] at e
    have u : IsUnit ((k:R)+1) := by
      have a : IsUnit ((k:ℂ)+1) := isUnit_iff_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_zero k))
      simpa using a.map (algebraMap ℂ R)
    exact u.mul_right_inj.mp e

end
end Theory.MatrixOscillator.Minor
