import FromAxioms.SpinElementary

/-!
# Light-cone coordinates and spinor frames

The light directions are represented by the diagonal entries of the
Hermitian matrix. The complex lower-left entry describes the screen.
A fixed boost followed by a half turn has no nonzero fixed vector.
-/
namespace FromAxioms.SpinAffine

open SpinFrame SpinElementary Complex Matrix
noncomputable section

def up (r : ℝ) : Four := ![r/2, 0, 0, r/2]
def down (r : ℝ) : Four := ![r/2, 0, 0, -r/2]
def plane (z : ℂ) : Four := ![0, z.re, z.im, 0]
def time (r : ℝ) : Four := ![r, 0, 0, 0]
def axis (r : ℝ) : Four := ![0, 0, 0, r]

def rot := H I
def swap := W 1
def stretch := H 2
def boost := H (2*I)

theorem decompose (v : Four) :
    v = up (v 0 + v 3) + plane (v 1 + v 2 * I) + down (v 0 - v 3) := by
  ext i
  fin_cases i <;> simp [up, plane, down] <;> ring

theorem decompose_axes (v : Four) :
    v = time (v 0) + axis (v 3) + plane (v 1) + plane (v 2 * I) := by
  ext i
  fin_cases i <;> simp [time, axis, plane]

theorem change_mul (a b : Spinor) (v : Four) :
    change (a*b) v = change a (change b v) := by
  have hm (c : Spinor) (u : Four) : change c u = matrix c *ᵥ u := by
    rw [matrix, LinearMap.toMatrix'_mulVec]
  rw [hm, matrix_mul, hm, hm, Matrix.mulVec_mulVec]

theorem change_one (v : Four) : change 1 v = v := by
  simp [change, mat_one, unpack_pack]

theorem change_matrix (a : Spinor) (v : Four) : matrix a *ᵥ v = change a v := by
  rw [matrix, LinearMap.toMatrix'_mulVec]

theorem rot_action (v : Four) :
    change rot v = ![v 0,-v 1,-v 2,v 3] := by
  ext i
  fin_cases i <;> norm_num [change, rot, H_mat I_ne_zero, pack, unpack, Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.inv_I]

theorem swap_action (v : Four) :
    change swap v = ![v 0,-v 1,v 2,-v 3] := by
  ext i
  fin_cases i <;> norm_num [change, swap, W_mat one_ne_zero, pack, unpack, Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

theorem stretch_action (z : ℂ) : change stretch (plane z) = plane z := by
  ext i
  fin_cases i <;> norm_num [change, stretch, H_mat two_ne_zero, pack, unpack, plane,
    Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply] <;> ring

theorem boost_action (v : Four) :
    change boost v = ![(17*v 0 + 15*v 3)/8,-v 1,-v 2,(15*v 0 + 17*v 3)/8] := by
  ext i
  fin_cases i <;> norm_num [change, boost, H_mat (mul_ne_zero two_ne_zero I_ne_zero), pack,
    unpack, Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> ring

def pre (v : Four) : Four :=
  ![(-3*v 0 + 5*v 3)/6, -v 1 / 2, -v 2 / 2, (5*v 0 - 3*v 3)/6]

theorem pre_add (u v : Four) : pre (u+v) = pre u + pre v := by
  ext i
  fin_cases i <;> simp [pre] <;> ring

theorem continuous_pre : Continuous pre := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pre] <;> fun_prop

theorem pre_right (v : Four) : change boost (pre v) - pre v = v := by
  rw [boost_action]
  ext i
  fin_cases i <;> simp [pre] <;> ring

theorem pre_left (v : Four) : pre (change boost v - v) = v := by
  rw [boost_action]
  ext i
  fin_cases i <;> simp [pre] <;> ring

theorem shear_up (z : ℂ) (r : ℝ) : change (X z) (up r) = up r := by
  ext i
  fin_cases i <;> norm_num [change,X_mat,pack,unpack,up,Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem shear_plane (z w : ℂ) :
    change (X z) (plane w) = plane w + up (2 * (z*w).re) := by
  ext i
  fin_cases i <;> norm_num [change,X_mat,pack,unpack,up,plane,Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

theorem shear_down (z : ℂ) (r : ℝ) :
    change (X z) (down r) =
      down r + plane (r * star z) + up (r * (z.re^2 + z.im^2)) := by
  ext i
  fin_cases i <;> norm_num [change,X_mat,pack,unpack,up,plane,down,Matrix.vecMul,
    dotProduct, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring_nf <;> simp

end
end FromAxioms.SpinAffine
