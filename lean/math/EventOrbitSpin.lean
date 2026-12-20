import math.EventOrbitLab
import math.EventSnapshot

/-!
# The generator and drifting mode for the orbital clock

The orbital motion supplies a constant skew generator in every
laboratory frame. Its drift chain is constructed algebraically and
does not require the orbit to be stable.
-/
namespace Theory.EventGeometry.Orbital.Circle
noncomputable section
open Matrix JacobiEvolution JacobiEvolution.Coupled.Full Raychaudhuri
open scoped Matrix.Norms.Operator

variable (C : Circle) (Q : Mat)

def generator : Mat :=
  !![0,0,C.angularRate; 0,0,0; -C.angularRate,0,0]

def rotation := Qᵀ * C.generator * Q

theorem skew : C.generatorᵀ = -C.generator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator]

theorem rotation_skew : (C.rotation Q)ᵀ = - C.rotation Q := by
  rw [rotation,transpose_mul,transpose_mul,C.skew,transpose_transpose,neg_mul,mul_neg,
    Matrix.mul_assoc]

theorem rotate_rate (t : ℝ) :
    HasDerivAt C.rotate (C.rotate t * C.generator) t := by
  have k : HasDerivAt (fun s => C.angularRate*s) C.angularRate t := by
    simpa using (hasDerivAt_id' t).const_mul C.angularRate
  have a := k.cos
  have b := k.sin
  have c := k.sin.neg
  simp only [Pi.neg_def,neg_mul] at a b c
  apply (hasDerivAt_matrix_iff _ _ _).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotate,generator,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals first | exact a | exact b | exact c | exact hasDerivAt_const _ _

theorem rotated_rate (o : Q * Qᵀ = 1) (t : ℝ) :
    HasDerivAt (fun u => C.rotate u * Q) (C.rotate t * Q * C.rotation Q) t := by
  apply (hasDerivAt_mul (C.rotate_rate t) (hasDerivAt_const t Q)).congr_deriv
  rw [mul_zero,add_zero,rotation,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (C.rotate t) Q,o,mul_one]

theorem rotating (o : Q * Qᵀ = 1) : Rotating (C.experiment Q) (C.rotation Q) := by
  intro t
  have h := C.rotated_rate Q o t
  have a := hasDerivAt_mul (Holography.hasDerivAt_transpose h)
    (hasDerivAt_const t (diagonal C.a C.b))
  apply (hasDerivAt_mul a h).congr_deriv
  rw [transpose_mul _ (C.rotation Q),C.rotation_skew]
  change _ = C.matrix Q t * _ - _ * C.matrix Q t
  unfold matrix
  noncomm_ring

def last (x : ℝ) : Mat := !![0,0,0; 0,0,0; 0,0,x]
def top (x : ℝ) : Mat := !![0,0,x; 0,0,0; 0,0,0]

theorem drift : Drift (diagonal C.a C.b) C.generator
    (top (-2*C.angularRate)) (last C.b) (last (2*C.a+C.b))
    (top (-(2*C.a+C.b)*C.angularRate)) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator,top,last]
    nlinarith [C.angularRate_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator,diagonal,top,last,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator,top,last]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator,diagonal,top,last,Matrix.mul_apply,Fin.sum_univ_succ]
    linear_combination (2*C.a+C.b)*C.angularRate_sq
  · intro k
    have e := congrArg (fun M : Mat => M 2 2) k
    simp [last] at e
    linarith [C.a_pos,C.b_pos]

theorem transformed {K Ω X Y P R : Mat} (d : Drift K Ω X Y P R) (o : Q*Qᵀ = 1) :
    Drift (Qᵀ*K*Q) (Qᵀ*Ω*Q) (Qᵀ*X) (Qᵀ*Y) (Qᵀ*P) (Qᵀ*R) := by
  have a (M N : Mat) : Qᵀ*M*Q * (Qᵀ*N) = Qᵀ * (M*N) := by
    rw [Matrix.mul_assoc (Qᵀ*M),← Matrix.mul_assoc Q Qᵀ,o,one_mul,Matrix.mul_assoc]
  constructor
  · rw [a,← mul_add,d.first]
  · rw [a,a,← mul_sub,d.second]
  · rw [a,← mul_add,d.fixed,mul_zero]
  · rw [a,a,← mul_sub,d.rest,mul_zero]
  · intro e
    apply d.live
    simpa only [← Matrix.mul_assoc,o,one_mul,mul_zero] using congrArg (Q * ·) e

theorem hasDrift (o : Q * Qᵀ = 1) :
    HasDrift ((C.experiment Q).K 0) (C.rotation Q) := by
  change HasDrift (C.matrix Q 0) _
  rw [matrix,rotate_zero,one_mul]
  exact ⟨_,_,_,_,transformed Q C.drift o⟩

end
end Theory.EventGeometry.Orbital.Circle
