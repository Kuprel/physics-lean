import FromAxioms.SpinOrbit
import FromAxioms.Qubit

/-!
# Lifting every proper, future-preserving Lorentz transformation

First match the image of a fixed light ray. What remains fixes the ray,
so the plane-motion classification reduces the lift to a shear and the
qubit rotation. This proves surjectivity without choosing a logarithm
of a Lorentz matrix.
-/

namespace FromAxioms.SpinLift
open SpinFrame Wigner Matrix
open Complex (I)
noncomputable section

def rot (t : ℝ) : Spinor :=
  ⟨Qubit.U t, by simp [Qubit.U, det_fin_two, ← Complex.exp_add]⟩

theorem mat_rot (t : ℝ) : mat (rot t) = Qubit.U t := rfl

theorem rot_add (s t : ℝ) : rot (s+t) = rot s * rot t :=
  mat_injective (Qubit.U_add s t)

theorem rot_two_pi : rot (2*Real.pi) = -1 :=
  mat_injective Qubit.U_two_pi

theorem pack_qubit (p : Four) :
    pack p = (2:ℂ) • Qubit.ρ (p 1) (p 2) (p 3) + ((p 0:ℂ)-1) • (1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack,Qubit.ρ_eq] <;> ring

theorem matrix_rot (t : ℝ) : matrix (rot t) = Wigner.rotZ t := by
  apply Matrix.mulVec_injective
  funext p
  apply SpinFrame.injective
  rw [covariance,mat_rot,pack_qubit,pack_qubit,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,mul_one,
    Qubit.U_rotates,mul_eq_one_comm.mp (Qubit.U_unitary t)]
  simp [Wigner.rotZ,Matrix.mulVec,dotProduct,Fin.sum_univ_four,mul_comm,sub_eq_add_neg]

def shear (a b : ℝ) : Spinor :=
  ⟨!![1,-(a:ℂ)+b*I;0,1], by simp [det_fin_two]⟩

theorem matrix_shear (a b : ℝ) : matrix (shear a b) = Gauge.shiftFrame a b := by
  apply Matrix.mulVec_injective
  funext p
  apply SpinFrame.injective
  rw [covariance]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [shear,mat,pack,Gauge.shiftFrame,Matrix.mul_apply,Fin.sum_univ_two,
      sq,dotProduct,Fin.sum_univ_four] <;> ring

theorem lift_move (a b t : ℝ) :
    project (shear a b * rot t) = (Helicity.move a b t : Helicity.properFrames) := by
  apply Subtype.ext
  apply Wigner.toMatrix_injective
  change matrix (shear a b * rot t) = Wigner.planeMotion a b t
  rw [matrix_mul,matrix_shear,matrix_rot]
  rfl

theorem onto : Function.Surjective project := by
  intro g
  obtain ⟨A,hA⟩ := SpinOrbit.massless (g • lightRay)
  have k : (project A)⁻¹ * g ∈ Helicity.littleGroup := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul,inv_smul_eq_iff]
    exact hA.symm
  obtain ⟨a,b,t,e⟩ := Helicity.exists_move ⟨_,k⟩
  refine ⟨A * (shear a b * rot t), ?_⟩
  rw [map_mul,lift_move,← e]
  exact mul_inv_cancel_left _ _

theorem distinct (A : Spinor) : A ≠ -A := by
  intro e
  have h : mat A = -mat A := congrArg mat e
  have z : mat A = 0 := by
    ext i j
    have e' : mat A i j = -mat A i j := congrArg (fun M : Mat => M i j) h
    change mat A i j = 0
    linear_combination e' / 2
  have d := det_mat A
  rw [z,det_zero] at d
  exact zero_ne_one d

theorem two_lifts (g : Helicity.properFrames) :
    ∃ A : Spinor, A ≠ -A ∧ ∀ B, project B = g ↔ B = A ∨ B = -A := by
  obtain ⟨A,rfl⟩ := onto g
  exact ⟨A,distinct A,fun B => fiber B A⟩

end
end FromAxioms.SpinLift
