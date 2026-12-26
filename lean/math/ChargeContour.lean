import Mathlib
import math.Irreducible

/-!
# A compactly supported time average with an exponential frequency bound

At angle x use time R sin x and weight exp(a R cos x). A contour
shift makes the Fourier integrand have norm one at any E above a.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

variable {a b m E R : ℝ}

def oscillation (a E R : ℝ) (z : ℂ) :=
  Complex.exp ((R:ℂ) * ((a:ℂ)*Complex.cos z + (E:ℂ)*Complex.sin z*Complex.I))

theorem shift_exists (p : 0 < a) (q : a < E) :
    ∃ y : ℝ, a*cosh y = E*sinh y := by
  let y := log ((E+a)/(E-a))/2
  have h : 0 < E-a := sub_pos.mpr q
  have j : exp y * exp y = (E+a)/(E-a) := by
    rw [← exp_add,show y+y = log ((E+a)/(E-a)) by unfold y; ring,
      exp_log (div_pos (by linarith) h)]
  have k := (eq_div_iff h.ne').mp j
  refine ⟨y,?_⟩
  rw [cosh_eq,sinh_eq,exp_neg]
  have v := exp_pos y
  field_simp
  linarith only [k]

theorem flat {y : ℝ} (h : a*cosh y = E*sinh y) (R x : ℝ) :
    ‖oscillation a E R (x+(y:ℂ)*Complex.I)‖ = 1 := by
  rw [oscillation,Complex.norm_exp,exp_eq_one_iff]
  simp only [Complex.cos_add,Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I,
    ← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_cosh,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_add,
    add_zero,mul_one,sub_zero]
  linear_combination R*cos x*h

theorem contour (a E R y : ℝ) :
    (∫ x : ℝ in (0:ℝ)..2*π, oscillation a E R x) =
    ∫ x : ℝ in (0:ℝ)..2*π, oscillation a E R (x+(y:ℂ)*Complex.I) := by
  have c : Differentiable ℂ (oscillation a E R) := by unfold oscillation; fun_prop
  have w := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (oscillation a E R) 0 (2*π+(y:ℂ)*Complex.I) c.differentiableOn
  have d (s : ℝ) : oscillation a E R (2*π+(s:ℂ)*Complex.I) =
      oscillation a E R ((s:ℂ)*Complex.I) := by
    rw [add_comm,oscillation,Complex.cos_add_two_pi,Complex.sin_add_two_pi]
    rfl
  simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,sub_zero,mul_one,zero_add,add_zero,
    Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,d,add_sub_cancel_right,
    sub_eq_zero] at w
  exact w

def circle : Set ℝ := Ioc 0 (2*π)

def weight (a R x : ℝ) := exp (a*R*cos x)

def amplitude (a E R : ℝ) :=
  ∫ x in circle, (weight a R x : ℂ) * Complex.exp (((R*sin x*E:ℝ):ℂ)*Complex.I)

theorem amplitude_bound (p : 0 < a) (q : a < E) (R : ℝ) :
    ‖amplitude a E R‖ ≤ 2*π := by
  obtain ⟨y,h⟩ := shift_exists p q
  have v : 0 < 2*π := by positivity
  have j (x : ℝ) : (weight a R x : ℂ) * Complex.exp (((R*sin x*E:ℝ):ℂ)*Complex.I) =
      oscillation a E R x := by
    rw [weight,Complex.ofReal_exp,← Complex.exp_add,oscillation]
    simp only [Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin]
    congr 1
    ring
  simp only [amplitude,j,circle]
  rw [← intervalIntegral.integral_of_le v.le,contour a E R y,
    intervalIntegral.integral_of_le v.le]
  apply (norm_integral_le_integral_norm _).trans
  simp only [flat h]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left v.le,mul_one]

end
end Theory.ChargeDecay
