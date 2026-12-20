import math.MinorAnnihilator
import math.MinorProjection

/-!
# Centered trace insertion in a matrix minor

The quadratic identity in the quotient suffices to evaluate the
trace of every centered matrix power. The scalar follows from a
two-term recurrence. No particle coordinates are used.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Matrix MvPolynomial

variable {N k : ℕ} {R : Type} [CommRing R]

theorem matrix_step (A : Matrix (Fin N) (Fin N) R) (t c : R)
    (e : A*A = (-t) • A) (q : ℕ) :
    A * (A + c • 1)^q = (c-t)^q • A := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.smul_mul,Matrix.mul_add,e,
      Matrix.mul_smul,Matrix.mul_one,← add_smul,smul_smul,pow_succ,add_comm (-t),sub_eq_add_neg]

theorem matrix_trace (A : Matrix (Fin N) (Fin N) R) (t c : R)
    (e : A*A = (-t) • A) (v : Matrix.trace A = t) (q : ℕ) :
    Matrix.trace ((A + c • 1)^q) = ((N:R)+1)*c^q - (c-t)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ',Matrix.add_mul,matrix_step A t c e,Matrix.smul_mul,Matrix.one_mul,
      Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
      v,ih,pow_succ,pow_succ]
    ring

def shiftUnit (N : ℕ) : ℂ := -(N:ℂ)⁻¹
def sign (N q : ℕ) : ℂ := ((N:ℂ)+1)*shiftUnit N ^ q - (shiftUnit N - 1)^q

def reduceCenter (N : ℕ) : Ring N →+* Test N := (reduce N).comp (center N).toRingHom

theorem centered_matrix (N : ℕ) :
    (matrix N).map (reduceCenter N) =
      entry N + (reduce N (C (shiftUnit N)) * total N) • 1 := by
  ext i j
  change reduce N (center N (X (i,j))) =
    reduce N (X (i,j)) + (reduce N (C (shiftUnit N)) * total N) * (1 : Matrix _ _ _) i j
  rw [center_X,Matrix.one_apply,shiftUnit,total]
  split
  · rw [mean,map_sub,map_mul,map_neg,map_neg,mul_one,trace]
    ring
  simp

theorem reduce_probe (N q : ℕ) :
    reduce N (probe N q) = reduce N (C (sign N q) * trace N ^ q) := by
  change reduceCenter N (Matrix.trace (matrix N ^ q)) = _
  rw [AddMonoidHom.map_trace,Matrix.map_pow,centered_matrix,
    matrix_trace _ _ _ (square N) (entry_trace N),sign]
  simp only [map_mul,map_add,map_one,map_sub,map_pow,map_natCast]
  change ((N:Test N)+1)*(reduce N (C (shiftUnit N)) * total N)^q -
    (reduce N (C (shiftUnit N)) * total N - total N)^q =
    (((N:Test N)+1)*reduce N (C (shiftUnit N))^q -
      (reduce N (C (shiftUnit N))-1)^q) * total N^q
  rw [sub_mul,mul_assoc,mul_pow,← mul_pow,← mul_pow,sub_mul,one_mul]

theorem insert (h : k ≤ N) (q : ℕ) (f : Ring N) :
    pair (raw N k) (probe N q * f) =
      sign N q * pair (raw N k) (trace N ^ q * f) := by
  rw [tested (reduce_probe N q) h f,mul_assoc,pair_smul]

end
end Theory.MatrixOscillator.Minor
