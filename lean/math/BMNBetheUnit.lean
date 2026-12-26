import math.BMNBethePhase
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Keeping both phases of the scattering equation
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real
open Complex (I)

def cis (x : ℝ) := Complex.exp (x*I)

theorem cis_formula (x : ℝ) : cis x = cos x + sin x * I := by
  rw [cis,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

@[simp] theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis]

theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cis_neg (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
  rw [cis,cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem cis_pow (x : ℝ) (n : ℕ) : cis x ^ n = cis (n*x) := by
  rw [cis,cis,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_natCast_mul]

theorem phase_eq (x y : ℝ) :
    cis (2*x) = cis (2*y) ↔ ∃ k : ℤ, x = k*π+y := by
  rw [cis,cis,Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  push_cast
  constructor
  · intro h
    apply_fun Complex.im at h
    simp at h
    linarith
  rintro rfl
  push_cast
  ring

theorem atan_factor (s : ℝ) :
    cis (2*arctan s) = (1+s*I)/(1-s*I) := by
  have a : 1+(s:ℂ)*I ≠ 0 := by
    intro h
    apply_fun Complex.re at h
    simp at h
  have b : 1-(s:ℂ)*I ≠ 0 := by
    intro h
    apply_fun Complex.re at h
    simp at h
  rw [cis,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_arctan,Complex.arctan]
  rw [show ∀ z : ℂ, 2*(-I/2*z)*I = z by
    intro z
    rw [show 2*(-I/2*z)*I = -(I*I)*z by ring,Complex.I_mul_I,neg_neg,one_mul]]
  exact Complex.exp_log (div_ne_zero a b)

def rapidity (x w : ℝ) := w*cos x/sin x

def scatter (x w : ℝ) : ℂ := (rapidity x w + I)/(rapidity x w - I)

theorem rapidity_factor {x w : ℝ} (hs : sin x ≠ 0) (hc : 0 < cos x) (hw : 0 < w) :
    cis (2*arctan (tan x / w)) = scatter x w := by
  have h : rapidity x w ≠ 0 := div_ne_zero (by positivity) hs
  have z := Complex.ofReal_ne_zero.mpr h
  rw [atan_factor,show tan x / w = (rapidity x w)⁻¹ by
    rw [tan_eq_sin_div_cos,rapidity,inv_div]; ring,Complex.ofReal_inv,scatter,← mul_div_mul_left _ _ z]
  congr 1 <;> field_simp


theorem scatter_neg (x w : ℝ) : scatter (-x) w = (scatter x w)⁻¹ := by
  have h : rapidity (-x) w = -rapidity x w := by simp [rapidity,div_neg]
  rw [scatter,scatter,h,Complex.ofReal_neg,inv_div,
    show ∀ a : ℂ, -a+I = -(a-I) by intro a; ring,
    show ∀ a : ℂ, -a-I = -(a+I) by intro a; ring,neg_div_neg_eq]

def Quantized (J : ℕ) (x w F : ℝ) :=
  cis (2*(((J:ℝ)+2)*x)) = scatter x w * cis (2*F)

theorem quantized_iff {x w : ℝ} (hs : sin x ≠ 0) (hc : 0 < cos x) (hw : 0 < w)
    (J : ℕ) (F : ℝ) :
    Quantized J x w F ↔ ∃ k : ℤ, ((J:ℝ)+2)*x = k*π + arctan (tan x/w) + F := by
  rw [Quantized,← rapidity_factor hs hc hw,← cis_add,← mul_add,phase_eq]
  simp only [add_assoc]

theorem Quantized.neg {x w F : ℝ} {J : ℕ} (h : Quantized J x w F) :
    Quantized J (-x) w (-F) := by
  rw [Quantized,mul_neg,mul_neg,cis_neg,h,scatter_neg,mul_neg,cis_neg,mul_inv]

end
end Theory.PlaneWave.Bethe
