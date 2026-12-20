import math.EventOrbitAxes
import math.EventSpectralStability

/-!
# The shadow's axis is determined only up to reversal

The axis points along the propagation direction of a photon at the
center of the cap. The apparent direction on the sky reverses that
convention. Either convention has exactly the same twofold ambiguity.
-/
namespace Theory.EventGeometry.Orbital.Circle
noncomputable section
open Matrix Real JacobiEvolution.Coupled

variable (C : Circle) (Q : Mat) (t : ℝ)

def axis : Axis := ![(C.center C.rider).x,0,(C.center C.rider).y]
def direction : Axis := (C.rotate t * Q)ᵀ *ᵥ C.axis

theorem unit_axis : C.axis ⬝ᵥ C.axis = 1 := by
  have a := (C.center C.rider).unit
  simpa [axis,center,dotProduct,Fin.sum_univ_three,sq] using a

theorem unit_direction (q : Q*Qᵀ = 1) : C.direction Q t ⬝ᵥ C.direction Q t = 1 := by
  rw [direction,rotated_dot,C.unit_axis]
  rw [transpose_transpose,mul_eq_one_comm,transpose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (C.rotate t) Q,q,mul_one,C.orthogonal]

theorem sky_frame (v : Sky) (x : Axis) (e : (C.rotate t * Q) *ᵥ x = ![v.x,v.h,v.y]) :
    C.threshold C.rider v ↔ cos (C.radius C.rider) ≤ C.direction Q t ⬝ᵥ x := by
  rw [C.threshold_iff,C.cap,direction,mulVec_transpose,← dotProduct_mulVec,e]
  simp [axis,center,Sky.dot,dotProduct,Fin.sum_univ_three]

theorem signs_direction (i j : ℝ) :
    C.direction (signs i j * Q) t = i • C.direction Q t := by
  have h : signs i j *ᵥ C.axis = i • C.axis := by
    funext k
    fin_cases k <;> simp [signs,axis,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  rw [direction,← Matrix.mul_assoc,C.rotate_signs,Matrix.mul_assoc,transpose_mul,signs_self,
    ← mulVec_mulVec,h,mulVec_smul,direction]

theorem two_choices {p : Snapshot} {S : Mat}
    (g : Full.Good p) (q : Q*Qᵀ = 1) (s : S*Sᵀ = 1)
    (e : p = Full.sample (C.experiment Q) t) (f : p = Full.sample (C.experiment S) t) :
    C.direction Q t = C.direction S t ∨ C.direction Q t = -C.direction S t := by
  obtain ⟨i,j,h,_,rfl⟩ := C.axes g q s e f
  rw [signs_direction]
  rcases sq_eq_one_iff.mp h with k | k <;> simp [k]

def flip : Mat := signs (-1) 1

theorem flip_det : flip.det = 1 := by simp [flip,signs,Fin.prod_univ_three]

theorem flip_orthogonal : flip * flipᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip,signs]

theorem flip_fixed :
    flipᵀ * diagonal C.a C.b * flip = diagonal C.a C.b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flip,signs,diagonal,mul_diagonal]

theorem same_history : C.experiment (flip*Q) = C.experiment Q := by
  have e : C.matrix (flip*Q) = C.matrix Q := by
    funext s
    have v : C.rotate s * (flip * Q) = flip * (C.rotate s * Q) := by
      rw [← Matrix.mul_assoc,flip,C.rotate_signs,Matrix.mul_assoc]
    rw [matrix,matrix,v,transpose_mul flip,Matrix.mul_assoc _ flipᵀ,
      Matrix.mul_assoc,← Matrix.mul_assoc (flipᵀ * _),C.flip_fixed,Matrix.mul_assoc]
  simp [experiment,e]

theorem opposite (q : Q * Qᵀ = 1) :
    (flip*Q)*(flip*Q)ᵀ = 1 ∧ (flip*Q).det = Q.det ∧
    (∀ s, Full.sample (C.experiment (flip*Q)) s = Full.sample (C.experiment Q) s) ∧
    C.direction (flip*Q) t = -C.direction Q t ∧
    C.direction (flip*Q) t ≠ C.direction Q t := by
  have v : C.direction (flip*Q) t = -C.direction Q t := by
    rw [flip,signs_direction,neg_one_smul]
  refine ⟨?_,?_,fun s => by rw [C.same_history],v,?_⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc flip Q,q,mul_one,flip_orthogonal]
  · rw [Matrix.det_mul,flip_det,one_mul]
  · intro h
    have e := congrArg (fun y => y ⬝ᵥ C.direction Q t) (v.symm.trans h)
    norm_num [C.unit_direction Q t q] at e

end
end Theory.EventGeometry.Orbital.Circle
