import math.CHSHDeficit

/-!
# The CHSH deficit is a sum of two squared residuals
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

def r : ℝ := √2 / 2
def c : ℂ := ↑r

theorem r_sq : r^2 = 1/2 := by rw [r,div_pow,root2]; norm_num
theorem r_pos : 0 < r := by unfold r; positivity
theorem r_le : r ≤ 1 := by nlinarith [r_sq]
theorem c_sq : c*c = 1/2 := by rw [← sq,c,← ofReal_pow,r_sq]; norm_num
theorem c_norm : ‖c‖ = r := by rw [c,norm_real,Real.norm_eq_abs,abs_of_pos r_pos]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v : H}

def plus (B : Side H) : H →ₗ[ℂ] H := c • (B.Z.toLinearMap + B.X.toLinearMap)
def minus (B : Side H) : H →ₗ[ℂ] H := c • (B.Z.toLinearMap - B.X.toLinearMap)

theorem plus_apply (B : Side H) (v : H) : plus B v = c • (B.Z v + B.X v) := rfl
theorem minus_apply (B : Side H) (v : H) : minus B v = c • (B.Z v - B.X v) := rfl

theorem squares (A B : Side H) (hv : ‖v‖ = 1) :
    ‖A.Z v - plus B v‖^2 + ‖A.X v - minus B v‖^2 = √2 * (2*√2 - score A B v) := by
  rw [plus_apply,minus_apply,norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ)]
  simp only [inner_smul_right,inner_add_right,inner_sub_right,norm_smul,c_norm,mul_pow,
    r_sq,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),LinearIsometry.norm_map,hv,
    RCLike.re_to_complex,score]
  simp only [c,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,add_re,sub_re,r]
  linear_combination -2 * root2

theorem residuals {δ : ℝ} (hv : ‖v‖ = 1) (hq : 2*√2 - score A B v ≤ δ) :
    ‖A.Z v - plus B v‖ ≤ error δ ∧ ‖A.X v - minus B v‖ ≤ error δ := by
  have h := (squares A B hv).le.trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
  exact ⟨Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans h),
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h)⟩

theorem upper (A B : Side H) (hv : ‖v‖ = 1) : score A B v ≤ 2 * √2 := by
  have h : 0 ≤ √2 * (2*√2 - score A B v) :=
    (squares A B hv) ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

end
end Theory.Rigidity
