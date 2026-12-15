import FromAxioms.SpinPoincare

/-!
# Elementary spinor transformations

Use upper and lower shears in SL(2,ℂ). On the open set where the lower
left entry is nonzero the three parameters in X(s) W(t) X(u) are
continuous functions of the entries. The complementary triangular
case has just two parameters.
-/
namespace FromAxioms.SpinElementary

open SpinFrame Matrix
noncomputable section

def X (z : ℂ) : Spinor := ⟨!![1,z;0,1], by simp [det_fin_two]⟩
def Y (z : ℂ) : Spinor := ⟨!![1,0;z,1], by simp [det_fin_two]⟩
def W (t : ℂ) := X t * Y (-t⁻¹) * X t
def H (t : ℂ) := W t * W (-1)

theorem X_mat (z : ℂ) : mat (X z) = !![1,z;0,1] := rfl
theorem Y_mat (z : ℂ) : mat (Y z) = !![1,0;z,1] := rfl

theorem continuous_X : Continuous X := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous fun z => (!![(1 : ℂ),z;0,1] : Mat) i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem continuous_Y : Continuous Y := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous fun z => (!![(1 : ℂ),0;z,1] : Mat) i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

local macro "entries" : tactic =>
  `(tactic| (apply mat_injective; simp only [mat_mul, mat_one, X_mat, Y_mat]
             ext i j; fin_cases i <;> fin_cases j <;>
               simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring))

theorem X_add (a b : ℂ) : X (a+b) = X a * X b := by entries
theorem Y_add (a b : ℂ) : Y (a+b) = Y a * Y b := by entries
theorem X_zero : X 0 = 1 := by entries
theorem Y_zero : Y 0 = 1 := by entries

theorem W_mat {t : ℂ} (ht : t ≠ 0) : mat (W t) = !![0,t;-t⁻¹,0] := by
  unfold W
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, X_mat, Y_mat, Matrix.mul_apply, Fin.sum_univ_two, ht]

theorem H_mat {t : ℂ} (ht : t ≠ 0) : mat (H t) = !![t,0;0,t⁻¹] := by
  unfold H
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, W_mat ht, W_mat (show (-1 : ℂ) ≠ 0 by simp), Matrix.mul_apply, Fin.sum_univ_two]

theorem H_mul {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) : H (s*t) = H s * H t := by
  apply mat_injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, H_mat hs, H_mat ht, H_mat (mul_ne_zero hs ht), Matrix.mul_apply,
      Fin.sum_univ_two, mul_comm]

theorem H_X {t : ℂ} (ht : t ≠ 0) (z : ℂ) : H t * X z * (H t)⁻¹ = X (t^2*z) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply mat_injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, H_mat ht, X_mat, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

theorem H_Y {t : ℂ} (ht : t ≠ 0) (z : ℂ) : H t * Y z * (H t)⁻¹ = Y (t⁻¹^2*z) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply mat_injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, H_mat ht, Y_mat, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

theorem W_X {t : ℂ} (ht : t ≠ 0) (z : ℂ) : W t * X z * (W t)⁻¹ = Y (-(t⁻¹^2*z)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply mat_injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, W_mat ht, X_mat, Y_mat, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

theorem W_Y {t : ℂ} (ht : t ≠ 0) (z : ℂ) : W t * Y z * (W t)⁻¹ = X (-(t^2*z)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply mat_injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, W_mat ht, X_mat, Y_mat, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

theorem big_mat (s t u : ℂ) (ht : t ≠ 0) :
    mat (X s * W t * X u) = !![-s*t⁻¹,t-s*t⁻¹*u;-t⁻¹,-t⁻¹*u] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, W_mat ht, X_mat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem small_mat (s t : ℂ) (ht : t ≠ 0) :
    mat (X s * H t) = !![t,s*t⁻¹;0,t⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat_mul, H_mat ht, X_mat, Matrix.mul_apply, Fin.sum_univ_two]

theorem big (g : Spinor) (h : mat g 1 0 ≠ 0) :
    g = X (mat g 0 0 / mat g 1 0) * W (-(mat g 1 0)⁻¹) * X (mat g 1 1 / mat g 1 0) := by
  have hd := det_mat g
  rw [det_fin_two] at hd
  apply mat_injective
  rw [big_mat _ _ _ (neg_ne_zero.mpr (inv_ne_zero h))]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  linear_combination -hd

theorem small (g : Spinor) (h : mat g 1 0 = 0) :
    mat g 0 0 ≠ 0 ∧ g = X (mat g 0 1 * mat g 0 0) * H (mat g 0 0) := by
  have hd := det_mat g
  rw [det_fin_two, h, mul_zero, sub_zero] at hd
  have hn := left_ne_zero_of_mul_eq_one hd
  refine ⟨hn,mat_injective ?_⟩
  rw [small_mat _ _ hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h, hn]
  exact (eq_inv_of_mul_eq_one_right hd)

end
end FromAxioms.SpinElementary
