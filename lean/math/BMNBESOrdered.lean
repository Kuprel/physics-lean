import math.BMNBESCharges

/-!
# An ordered charge product gives exactly half of the paired term
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real
open Complex (I)

def ordered (h x y w : ℝ) (j k : ℕ) :=
  (fourier h j k:ℂ) * charge h x w j * charge h y w k

def halfTerm (h x w : ℝ) (p : Pair) :=
  x * (w-1) * (-2*Bethe.ratio w / sinc x) * waveTerm h x w p / 2

variable {h x w : ℝ}

theorem upper_sign (p : Pair) : (-1:ℂ)^upper p = -(-1:ℂ)^lower p := by
  rw [upper,pow_add,oddIndex,pow_succ,pow_mul]
  norm_num

theorem opposite_swap (h x w : ℝ) (p : Pair) :
    ordered h x (-x) w (upper p) (lower p) = ordered h x (-x) w (lower p) (upper p) := by
  rw [ordered,ordered,fourier_swap h (lower p),Complex.ofReal_neg,charge_sign,charge_sign,
    upper_sign]
  ring

theorem charge_mul (h x w : ℝ) (j k : ℕ) :
    charge h x w j * charge h x w k =
      ↑(-4 * radius h x w ^ (j+k) * sin (j*x) * sin (k*x)) := by
  rw [charge_formula,charge_formula,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_ofNat,pow_add]
  linear_combination 4 * (radius h x w:ℂ)^j * (radius h x w:ℂ)^k *
    (sin (j*x):ℂ) * sin (k*x) * Complex.I_sq

theorem ordered_eq (h x w : ℝ) (p : Pair) :
    ordered h x (-x) w (lower p) (upper p) =
      ↑(4*coeff h (lower p) p.2*((-1)^lower p * radius h x w ^ (lower p + upper p)) *
        sin ((lower p:ℝ)*x)*sin ((upper p:ℝ)*x)) := by
  rw [ordered,charge_sign,upper_sign,neg_neg,upper,fourier_eq,← upper]
  rw [mul_assoc,mul_left_comm (charge _ _ _ _),charge_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

theorem radial_product (hh : 0 < h) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+16*h^2*sin x^2) (p : Pair) :
    (-1)^lower p * radius h x w ^ (lower p + upper p) =
      -radius h x w * Bethe.ratio w * (-Bethe.ratio w)^p.1 * Bethe.ratio w^p.2 := by
  have a : lower p + upper p = 1+2+2*p.1+2*p.2 := by unfold upper lower oddIndex; omega
  rw [a,pow_add,pow_add,pow_mul,pow_mul,pow_add,pow_one,radius_sq hh hs hw e,
    lower,pow_succ,← neg_one_mul (Bethe.ratio w),mul_pow]
  ring

theorem ordered_half (hh : 0 < h) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+16*h^2*sin x^2) (p : Pair) :
    ordered h x (-x) w (lower p) (upper p) = ↑(halfTerm h x w p) := by
  have hx : x ≠ 0 := by rintro rfl; simp at hs
  rw [ordered_eq,radial_product hh hs hw e,
    ← Bethe.sinc_identity ((lower p:ℝ)*x),← Bethe.sinc_identity ((upper p:ℝ)*x)]
  congr 1
  rw [halfTerm,waveTerm,profile,divided,radius,sinc_of_ne_zero hx]
  field_simp

end
end Theory.PlaneWave.BES
