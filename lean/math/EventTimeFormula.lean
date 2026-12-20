import math.EventClockArithmetic

/-!
# An arithmetic decoder of elapsed time

The final division is by the squared Frobenius norm of a nonzero
drift direction. No choice of its sign, phase or normalization is
needed. All inputs to the decoder are in one probability record.
-/
namespace Theory.EventGeometry.Orbital.Solver
noncomputable section
open Matrix JacobiEvolution.Coupled.Full
open Theory.EventGeometry.Orbital.Circle

def moment (W K : Mat) := projection W K
def X (W K : Mat) := (-2:ℝ) • (W * moment W K)
def Y (W K : Mat) := large W K • moment W K
def P (W K : Mat) := scale W K • moment W K
def R (W K : Mat) := -scale W K • (W * moment W K)

def elapsed (p : Snapshot) : ℝ :=
  let W := omega p
  let K := force p
  let A := output p (P W K) (R W K)
  let B := output p (X W K) (Y W K)
  (Aᵀ * B - (P W K)ᵀ * X W K).trace / ((P W K)ᵀ * P W K).trace

variable {W K V U M N Q : Mat}

theorem drift_change (o : Q * Qᵀ = 1) (d : Drift K W V U M N) :
    Drift (basis Q K) (basis Q W) (basis Q V) (basis Q U) (basis Q M) (basis Q N) := by
  have b (A B : Mat) : basis Q (A+B) = basis Q A + basis Q B := by
    rw [basis,basis,basis,mul_add,add_mul]
  have c (A B : Mat) : basis Q (A-B) = basis Q A - basis Q B := by
    rw [basis,basis,basis,mul_sub,sub_mul]
  have z : basis Q 0 = 0 := by simp [basis]
  constructor
  · rw [change_mul o,← b,d.first]
  · rw [change_mul o,change_mul o,← c,d.second]
  · rw [change_mul o,← b,d.fixed,z]
  · rw [change_mul o,change_mul o,← c,d.rest,z]
  · intro e
    have f := congrArg (fun T => Q*T*Qᵀ) e
    apply d.live
    simp only [basis,Matrix.mul_assoc,o,mul_one,mul_zero,zero_mul] at f
    simpa only [← Matrix.mul_assoc,o,one_mul] using f

theorem drift_axes (C : Circle) :
    let W := C.generator
    let K := diagonal C.a C.b
    Drift K W (X W K) (Y W K) (P W K) (R W K) := by
  let v := C.a*(2*C.a+C.b)
  have a : 0 < C.a := C.a_pos
  have b : 0 < C.b := C.b_pos
  have n : 0 < v := by unfold v; positivity
  have d := C.drift
  have h : Drift (diagonal C.a C.b) C.generator
      (v • top (-2*C.angularRate)) (v • last C.b) (v • last (2*C.a+C.b))
      (v • top (-(2*C.a+C.b)*C.angularRate)) := by
    constructor
    · rw [Matrix.mul_smul,← smul_add,d.first]
    · rw [Matrix.mul_smul,Matrix.mul_smul,← smul_sub,d.second]
    · rw [Matrix.mul_smul,← smul_add,d.fixed,smul_zero]
    · rw [Matrix.mul_smul,Matrix.mul_smul,← smul_sub,d.rest,smul_zero]
    · exact smul_ne_zero n.ne' d.live
  dsimp only [X,Y,P,R,scale,moment]
  rw [projection_eq,small_eq,large_eq]
  convert h using 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [generator,top,last,v] <;> ring

theorem drift_frame (C : Circle) (o : Q * Qᵀ = 1) :
    let W := basis Q C.generator
    let K := basis Q (diagonal C.a C.b)
    Drift K W (X W K) (Y W K) (P W K) (R W K) := by
  have b (r : ℝ) (A : Mat) : r • basis Q A = basis Q (r • A) := by
    rw [basis,basis,Matrix.mul_smul,Matrix.smul_mul]
  simp only [X,Y,P,R,moment,scale,small_change o,large_change o,
    projection_change o,change_mul o,b]
  exact drift_change o (drift_axes C)

theorem elapsed_eq {p : Snapshot} {C : Circle} {t : ℝ}
    (g : Good p) (d : Observed p C t) : elapsed p = t := by
  obtain ⟨Q,o,e⟩ := d
  obtain ⟨w,k⟩ := recovered g o e
  have chain : Drift ((C.experiment Q).K 0) (C.rotation Q)
      (X (omega p) (force p)) (Y (omega p) (force p))
      (P (omega p) (force p)) (R (omega p) (force p)) := by
    rw [w,k]
    change Drift (C.matrix Q 0) _ _ _ _ _
    rw [Circle.matrix,rotate_zero,one_mul]
    exact drift_frame C o
  subst p
  have l := (C.rotating Q o).elapsed (C.rotation_skew Q) chain t
  have b := chain.live
  rw [ne_eq,← trace_conjTranspose_mul_self_eq_zero_iff,conjTranspose_eq_transpose_of_trivial] at b
  simp only [elapsed,output_eq,l,trace_smul,smul_eq_mul]
  exact mul_div_cancel_right₀ _ b

end
end Theory.EventGeometry.Orbital.Solver
