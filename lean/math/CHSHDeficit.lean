import Mathlib

/-!
# The CHSH deficit is a sum of two squared residuals
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

def r : ℝ := √2 / 2
def c : ℂ := ↑r

theorem root2 : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
theorem r_sq : r^2 = 1/2 := by rw [r,div_pow,root2]; norm_num
theorem r_pos : 0 < r := by unfold r; positivity
theorem r_le : r ≤ 1 := by nlinarith [r_sq]
theorem c_sq : c*c = 1/2 := by rw [← sq,c,← ofReal_pow,r_sq]; norm_num
theorem c_norm : ‖c‖ = r := by rw [c,norm_real,Real.norm_eq_abs,abs_of_pos r_pos]

structure Side (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Z : H →ₗᵢ[ℂ] H
  X : H →ₗᵢ[ℂ] H
  zz : ∀ u, Z (Z u) = u
  xx : ∀ u, X (X u) = u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Separated (A B : Side H) : Prop where
  zz : ∀ v, A.Z (B.Z v) = B.Z (A.Z v)
  zx : ∀ v, A.Z (B.X v) = B.X (A.Z v)
  xz : ∀ v, A.X (B.Z v) = B.Z (A.X v)
  xx : ∀ v, A.X (B.X v) = B.X (A.X v)

variable {A B : Side H} {v : H}

theorem Separated.symm (h : Separated A B) : Separated B A :=
  ⟨fun v => (h.zz v).symm,fun v => (h.xz v).symm,
    fun v => (h.zx v).symm,fun v => (h.xx v).symm⟩

def score (A B : Side H) (v : H) : ℝ :=
  (⟪A.Z v,B.Z v⟫_ℂ).re + (⟪A.Z v,B.X v⟫_ℂ).re +
  (⟪A.X v,B.Z v⟫_ℂ).re - (⟪A.X v,B.X v⟫_ℂ).re

theorem score_swap (A B : Side H) (v : H) : score B A v = score A B v := by
  have h (x y : H) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) x y
  unfold score
  rw [h (B.Z v) (A.Z v),h (B.Z v) (A.X v),h (B.X v) (A.Z v),h (B.X v) (A.X v)]
  ring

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

def error (δ : ℝ) := √(√2 * δ)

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
