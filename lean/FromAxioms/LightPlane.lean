import FromAxioms.UnitarySchur
import FromAxioms.CompactMoments

/-!
# Coordinates on the light-ray stabilizer

The lower diagonal entry lies on the circle and the normalized upper
entry is a complex displacement. This gives continuous rotations and
shears and their conjugation rule.
-/

namespace FromAxioms.LightPlane
open MeasureTheory SpinFrame SpinLittle ContinuousSpin Matrix
noncomputable section

theorem diag (A : Light) : mat A.1 0 0 = (entry A)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := det_mat A.1
  rw [det_fin_two,triangular,mul_zero,sub_zero] at h
  exact h

theorem upper (A : Light) : mat A.1 0 1 = offset A * entry A :=
  (div_mul_cancel₀ _ (entry.toHomUnits A).ne_zero).symm

theorem ext {A B : Light} (d : entry A = entry B) (t : offset A = offset B) : A = B := by
  apply Subtype.ext
  apply Subtype.ext
  change mat A.1 = mat B.1
  ext i j
  fin_cases i <;> fin_cases j
  · exact (diag A).trans ((congrArg Inv.inv d).trans (diag B).symm)
  · exact (upper A).trans ((congrArg₂ (· * ·) t d).trans (upper B).symm)
  · exact (triangular A).trans (triangular B).symm
  · exact d

theorem continuous {X : Type*} [TopologicalSpace X] (f : X → Light)
    (d : Continuous (fun x => entry (f x))) (t : Continuous (fun x => offset (f x))) :
    Continuous f := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous fun x => mat (f x).1
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact (d.inv₀ (fun x => (entry.toHomUnits (f x)).ne_zero)).congr fun x => (diag _).symm
  · exact (t.mul d).congr fun x => (upper _).symm
  · exact (continuous_const (y := (0:ℂ))).congr fun x => (triangular _).symm
  · exact d

@[simp] theorem shear_d (u : ℂ) : entry (shear u) = 1 := by simp [shear,entry_move]
@[simp] theorem shear_t (u : ℂ) : offset (shear u) = u := by simp [shear,on_move]
@[simp] theorem spin_shear (u : ℂ) : spin (shear u) = 1 := by
  simp [spin,show root (shear u) = 1 from Circle.ext (shear_d u)]

@[simp] theorem t_one : offset 1 = 0 := by simp [offset,mat]

theorem shear_cont : Continuous shear := continuous _ (by simp; exact continuous_const) (by simp; exact continuous_id)

theorem shear_zero : shear 0 = 1 := ext (by simp) (by simp)

theorem shear_add (a b : ℂ) : shear (a+b) = shear a * shear b :=
  ext (by simp) (by simp [offset_mul])

theorem conjugate (A : Light) (u : ℂ) :
    A * shear u = shear (u * (spin A : ℂ)) * A :=
  ext (by simp) (by simp [offset_mul,add_comm])

def rotation (z : Circle) : Light := move 0 0 (2 * (z:ℂ).arg)

@[simp] theorem rot_d (z : Circle) : entry (rotation z) = (z:ℂ) := by
  rw [rotation,entry_move,mul_div_cancel_left₀ _ (by norm_num)]
  exact congrArg Subtype.val (Circle.exp_arg z)

@[simp] theorem rot_t (z : Circle) : offset (rotation z) = 0 := by
  simp [rotation,on_move]

theorem rot_cont : Continuous rotation :=
  continuous _ (by simp; exact continuous_subtype_val) (by simp; exact continuous_const)

theorem rot_one : rotation 1 = 1 := ext (by simp) (by simp)

theorem rot_mul (z w : Circle) : rotation (z*w) = rotation z * rotation w :=
  ext (by simp) (by simp [offset_mul])

theorem factor (A : Light) : shear (offset A) * rotation (root A) = A := by
  apply ext
  · rw [map_mul,shear_d,one_mul,rot_d]; rfl
  · simp [offset_mul]
end
end FromAxioms.LightPlane
