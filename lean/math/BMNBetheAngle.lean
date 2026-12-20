import math.BMNBetheLogSum

/-!
# The logarithm and its argument on the positive two-body branch
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real
open Complex (I)

def alpha (x w : ℝ) := arctan (tan x/w)
def axis (x w : ℝ) := cos x/cos (alpha x w)

theorem cos_alpha (x w : ℝ) : 0 < cos (alpha x w) := cos_arctan_pos _

theorem rotated (x r : ℝ) : cis (-x)*(1+r*cis (2*x)) = cis (-x)+r*cis x := by
  rw [mul_add,mul_one,mul_left_comm,← cis_add,show -x + 2*x = x by ring]

variable {x w : ℝ}

theorem ratio_pos (hw : 0 < w) : 0 < 1+ratio w := by
  linarith [(abs_lt.mp (ratio_bound hw)).1]

theorem axis_pos (hc : 0 < cos x) (w : ℝ) : 0 < axis x w :=
  div_pos hc (cos_alpha _ _)

theorem sine_ratio (hc : 0 < cos x) (hw : 0 < w) :
    (1+ratio w)*axis x w*sin (alpha x w) = (1-ratio w)*sin x := by
  have t : tan (alpha x w) = tan x/w := tan_arctan _
  rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos] at t
  rw [axis,show ∀ r a b c : ℝ, r*(a/b)*c = r*a*(c/b) by intros; ring,t,ratio]
  field_simp
  ring

theorem angle_factor (hc : 0 < cos x) (hw : 0 < w) :
    (1+(ratio w:ℂ)*cis (2*x)) = (↑((1+ratio w)*axis x w) : ℂ)*cis (x-alpha x w) := by
  apply mul_left_cancel₀ (cis_ne (-x))
  rw [rotated,mul_left_comm,← cis_add,show -x+(x-alpha x w) = -alpha x w by ring,
    cis_formula,cis_formula,cis_formula]
  have k : (1+ratio w)*axis x w*cos (alpha x w) = (1+ratio w)*cos x := by
    rw [axis,mul_assoc,div_mul_cancel₀ _ (cos_alpha _ _).ne']
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,cos_neg,sin_neg,mul_zero,zero_mul,
      add_zero,zero_add,sub_zero,mul_one]
  · linear_combination -k
  linear_combination sine_ratio hc hw

theorem log_factor (hx : x ∈ Set.Ioo (-(π/2)) (π/2)) (hw : 0 < w) :
    Complex.log (1+ratio w*cis (2*x)) =
      ↑(log (1+ratio w)+log (axis x w)) + ↑(x-alpha x w)*I := by
  have c := cos_pos_of_mem_Ioo hx
  have p := axis_pos c w
  have a : alpha x w ∈ Set.Ioo (-(π/2)) (π/2) := arctan_mem_Ioo _
  rw [angle_factor c hw,Complex.log_ofReal_mul (mul_pos (ratio_pos hw) p) (cis_ne _),
    log_mul (ratio_pos hw).ne' p.ne',cis,Complex.log_exp]
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,mul_zero,add_zero,mul_one]
    linarith [hx.1,a.2]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_zero,add_zero,mul_one]
  linarith [hx.2,a.1]


theorem real_kernel (hw : 0 < w) :
    (kernel (-ratio w : ℝ)).re = -ratio w+(1+ratio w)*log (1+ratio w) := by
  rw [kernel,Complex.ofReal_neg,sub_neg_eq_add,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_log (ratio_pos hw).le,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ← Complex.ofReal_add,Complex.ofReal_re]

theorem contrast_formula (hx : x ∈ Set.Ioo (-(π/2)) (π/2)) (hw : 0 < w) :
    contrast (-ratio w) x =
      -(1+ratio w)*cos x*log (axis x w) + (ratio w-1)*sin x*(x-alpha x w) := by
  rw [contrast,real_kernel hw,kernel,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,
    mul_add (cis (-x)),mul_neg (cis (-x)),mul_left_comm (cis (-x)),← cis_add,
    show -x+2*x=x by ring,
    ← mul_assoc (cis (-x)),rotated,log_factor hx hw,cis_formula,cis_formula]
  simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,cos_neg,sin_neg]
  ring

/-- The infinite half-phase on the positive branch, without any series. -/
theorem closed_form (hx : x ∈ Set.Ioo 0 (π/2)) (hw : 0 < w) :
    dressing x w = 2*(x-alpha x w)+2*rapidity x w*log (axis x w) := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
  have h := dressing_contrast hs hw
  rw [contrast_formula ⟨by linarith [hx.1,pi_pos],hx.2⟩ hw] at h
  apply mul_left_cancel₀ hs.ne'
  rw [h,ratio,rapidity]
  field_simp
  ring

end
end Theory.PlaneWave.Bethe
