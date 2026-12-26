import math.EventClockSolver

/-!
# Direct formulas for the two compressions and tangent direction

For an exact circular transfer there is no need to find eigenvectors
or order polynomial roots numerically. Two traces recover the two
compressions. A polynomial in the recovered matrices gives a nonzero
multiple of the tangent projector.
-/
namespace Theory.EventGeometry.Orbital.Solver
noncomputable section
open Matrix JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

def small (W : Mat) := - (W*W).trace / 2
def large (W K : Mat) := (W*W*K).trace / small W
def scale (W K : Mat) := 2*small W + large W K
def projection (W K : Mat) :=
  -(W*W) * (K + (small W + large W K) • (1 : Mat))

def basis (Q X : Mat) := Qᵀ*X*Q

theorem change_mul {Q : Mat} (o : Q*Qᵀ = 1) (X Y : Mat) :
    basis Q X * basis Q Y = basis Q (X*Y) := by
  unfold basis
  rw [Matrix.mul_assoc (Qᵀ*X),← Matrix.mul_assoc Q (Qᵀ*Y),← Matrix.mul_assoc Q Qᵀ,
    o,one_mul]
  simp only [Matrix.mul_assoc]

theorem change_trace {Q : Mat} (o : Q*Qᵀ = 1) (X : Mat) :
    (basis Q X).trace = X.trace := by
  rw [basis,Matrix.trace_mul_cycle,o,one_mul]

theorem small_change {Q : Mat} (o : Q*Qᵀ = 1) (W : Mat) :
    small (basis Q W) = small W := by rw [small,change_mul o,change_trace o]; rfl

theorem large_change {Q : Mat} (o : Q*Qᵀ = 1) (W K : Mat) :
    large (basis Q W) (basis Q K) = large W K := by
  rw [large,change_mul o,change_mul o,change_trace o,small_change o]; rfl

theorem projection_change {Q : Mat} (o : Q*Qᵀ = 1) (W K : Mat) :
    projection (basis Q W) (basis Q K) = basis Q (projection W K) := by
  have e (r : ℝ) : basis Q K + r • (1 : Mat) = basis Q (K+r • (1 : Mat)) := by
    rw [basis,basis,mul_add,add_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,
      mul_eq_one_comm.mp o]
  rw [projection,change_mul o,small_change o,large_change o,e,neg_mul,change_mul o,
    projection,neg_mul]
  simp [basis]

open Theory.EventGeometry.Orbital.Circle

theorem small_eq (C : Circle) : small C.generator = C.a := by
  simp [small,generator,Matrix.trace,diag,Fin.sum_univ_three,Matrix.mul_apply]
  linarith [C.angularRate_sq]

theorem large_eq (C : Circle) :
    large C.generator (diagonal C.a C.b) = C.b := by
  rw [large,small_eq,div_eq_iff C.a_pos.ne']
  simp [generator,Matrix.trace,diag,Fin.sum_univ_three,Matrix.mul_apply,diagonal]
  linear_combination C.b*C.angularRate_sq

theorem projection_eq (C : Circle) :
    projection C.generator (diagonal C.a C.b) = last (C.a*(2*C.a+C.b)) := by
  rw [projection,small_eq,large_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator,diagonal,last,Matrix.mul_apply,Fin.sum_univ_three]
  linear_combination (2*C.a+C.b)*C.angularRate_sq

def omega (p : Snapshot) := solve p.1.B (p.2.B - p.1.A)
def force (p : Snapshot) := p.1.B⁻¹ * (p.1.A*omega p - omega p*p.1.A - p.2.A)

variable {p : Snapshot} {C : Circle} {t : ℝ} {Q : Mat}

theorem recovered (g : Full.Good p) (o : Q*Qᵀ = 1) (e : p = Full.sample (C.experiment Q) t) :
    omega p = basis Q C.generator ∧ force p = basis Q (diagonal C.a C.b) := by
  subst p
  have w := Full.solution (t := t) (C.rotating Q o) (C.rotation_skew Q)
  refine ⟨solve_eq g w,?_⟩
  have k : omega (Full.sample (C.experiment Q) t) = Full.spin (Full.sample (C.experiment Q) t) :=
    (solve_eq g w).trans (g.spin_eq w).symm
  rw [force,k]
  change Full.initialForce _ = _
  rw [(Full.recover (C.rotating Q o) (C.rotation_skew Q) g).2]
  change C.matrix Q 0 = _
  rw [Circle.matrix,rotate_zero,one_mul]; rfl

end
end Theory.EventGeometry.Orbital.Solver
