import math.EventClockPrediction

/-!
# What the readings say about the instrument axes

Two admissible initial frames for the same full record differ by a
diagonal sign change in the principal frame. The radial and tangential
signs must agree. Both choices are realized by proper rotations.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix JacobiEvolution.Coupled

def signs (e f : ℝ) : Mat := Matrix.diagonal ![e,f,e]

theorem signs_self (e f : ℝ) : (signs e f)ᵀ = signs e f := Matrix.isSymm_diagonal _

theorem commutes {Q S X : Mat} (q : Q*Qᵀ = 1) (s : S*Sᵀ = 1)
    (h : Solver.basis Q X = Solver.basis S X) : X*(Q*Sᵀ) = (Q*Sᵀ)*X := by
  have e := congrArg (fun A => Q*A*Sᵀ) h
  have d (R : Mat) : Q*(Qᵀ*R) = R := by rw [← Matrix.mul_assoc,q,one_mul]
  simp only [Solver.basis,Matrix.mul_assoc,d,s,mul_one] at e
  simpa only [Matrix.mul_assoc] using e

theorem relative_orthogonal {Q S : Mat} (q : Q*Qᵀ = 1) (s : S*Sᵀ = 1) :
    (Q*Sᵀ)*(Q*Sᵀ)ᵀ = 1 := by
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc Q Sᵀ S,
    mul_eq_one_comm.mp s,mul_one,q]

theorem diagonal_commutes {d : Axis} (i : Function.Injective d) {T : Mat}
    (c : Matrix.diagonal d * T = T * Matrix.diagonal d) :
    T = Matrix.diagonal (fun j => T j j) := by
  ext j k
  by_cases h : j = k
  · simp [h]
  · have e := congrArg (fun A : Mat => A j k) c
    simp only [diagonal_mul,mul_diagonal] at e
    rw [mul_comm (T j k)] at e
    rw [Matrix.diagonal_apply_ne _ h]
    exact (mul_eq_mul_right_iff.mp e).resolve_left (i.ne h)

namespace Circle

variable (C : Circle) {Q S : Mat}

theorem axes {p : Snapshot} {t : ℝ} (g : Full.Good p) (q : Q*Qᵀ = 1) (s : S*Sᵀ = 1)
    (e : p = Full.sample (C.experiment Q) t) (f : p = Full.sample (C.experiment S) t) :
    ∃ i j : ℝ, i^2 = 1 ∧ j^2 = 1 ∧ Q = signs i j * S := by
  obtain ⟨u,v⟩ := Solver.recovered g q e
  obtain ⟨a,b⟩ := Solver.recovered g s f
  have k := commutes q s (v.symm.trans b)
  have w := commutes q s (u.symm.trans a)
  let T := Q*Sᵀ
  have d : Function.Injective ![-(C.a+C.b),C.b,C.a] := by
    intro i j
    have l := C.a_pos
    have r := C.a_lt_b
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have r : T = Matrix.diagonal (fun j => T j j) := diagonal_commutes d k
  have z : T 0 0 = T 2 2 := by
    have h := congrArg (fun M : Mat => M 0 2) w
    change (C.generator*T) 0 2 = (T*C.generator) 0 2 at h
    simp [generator,Matrix.mul_apply,Fin.sum_univ_three] at h
    exact mul_left_cancel₀ C.angularRate_pos.ne' (by linarith)
  have l : T = signs (T 0 0) (T 1 1) := by
    refine r.trans ?_
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp [z]
  have n : T*Tᵀ = 1 := relative_orthogonal q s
  have m (i : Fin 3) : T i i ^2 = 1 := by
    have a := congrArg (fun M : Mat => M i i) n
    conv_lhs at a => rw [r]
    simpa [diagonal_mul,sq] using a
  refine ⟨_,_,m 0,m 1,?_⟩
  rw [← l]
  simp only [T,Matrix.mul_assoc,mul_eq_one_comm.mp s,mul_one]

theorem rotate_signs (i j t : ℝ) :
    C.rotate t * signs i j = signs i j * C.rotate t := by
  ext a b
  rw [signs,diagonal_mul,mul_diagonal]
  fin_cases a <;> fin_cases b <;> simp [rotate,mul_comm]

end Circle
end
end Theory.EventGeometry.Orbital
