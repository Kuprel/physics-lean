import math.HusimiWindow

/-!
# Two complex components of the radial derivative
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

def slope (l r : ℕ) (y : ℝ) (z : ℂ) :=
  ((l:ℂ)+1-r) * filterMode l r y z + r * filterMode l (r+1) y z

def tilt (l r : ℕ) (y : ℝ) (z : ℂ) :=
  (-(r:ℂ)/(y:ℂ)^2) * filterMode (l+2) (r+1) y z

variable {l r : ℕ} {y : ℝ}

theorem shade_line (r : ℕ) (hy : 0 < y) (v z : ℂ) :
    HasDerivAt (fun t : ℝ => (shade r y (z+t • v):ℂ))
    (-(r:ℂ)*(v*conj z+conj v*z)*shade (r+1) y z / (y:ℂ)^2) 0 := by
  have a : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have b : (↑(‖z‖^2):ℂ) + ↑(y^2) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have g := (hasDerivAt_const (0:ℝ) (↑(y^2):ℂ)).div
    ((square_direction z v).add_const (↑(y^2):ℂ)) (by simpa using b)
  simp only [shade,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_add]
  simp only [Complex.ofReal_pow] at g
  apply (g.pow r).congr_deriv
  cases r with
  | zero => simp
  | succ r =>
    simp only [zero_smul,add_zero,Nat.add_sub_cancel,Pi.div_apply,Nat.cast_succ]
    simp only [Complex.ofReal_pow] at b
    rw [pow_succ _ (r+1),pow_succ _ r]
    field_simp
    ring

theorem filter_line (l r : ℕ) (hy : 0 < y) (v z : ℂ) :
    HasLineDerivAt ℝ (filterMode (l+1) r y)
      (v * slope l r y z + conj v * tilt l r y z) z v := by
  have a : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have w : (shade (r+1) y z:ℂ) * (conj z*z + (y:ℂ)^2) = shade r y z * (y:ℂ)^2 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,
      ← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_mul]
    simp only [shade,pow_succ]
    congr 1
    field_simp
  apply ((shade_line r hy v z).mul ((displacement z v).pow (l+1))).congr_deriv
  simp only [slope,tilt,filterMode,zero_smul,add_zero,Nat.add_sub_cancel,Nat.cast_succ,
    Pi.pow_apply,pow_add z,pow_one]
  field_simp
  linear_combination -v * (r:ℂ) * z^l * w

theorem slope_test (h : l+1 ≤ r) (hy : 0 < y) : Test (slope l r y) :=
  (filter_test (by omega : l ≤ r) hy).combine (filter_test (by omega : l ≤ r+1) hy) _ _

theorem filter_derivatives (h : l+1 ≤ r) (hy : 0 < y) :
    Derivatives (filterMode (l+1) r y) (slope l r y) (tilt l r y) := by
  refine ⟨filter_test h hy,slope_test h hy,?_,filter_line l r hy⟩
  have a := filter_test (by omega : l+2 ≤ r+1) hy
  unfold tilt
  simpa only [zero_mul,add_zero] using a.combine a (-(r:ℂ)/(y:ℂ)^2) 0

end
end Theory.Husimi
