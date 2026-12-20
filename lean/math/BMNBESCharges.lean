import math.BMNBESSeries
import math.BMNBetheUnit

/-!
# The Zhukovsky variables and complex charges at opposite momenta
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real
open Complex (I)
open Bethe (cis rapidity)

def radius (h x w : ℝ) := (w-1)/(4*h*sin x)

/-- The inverse of x⁺ on the physical sheet. The inverse of x⁻ is the conjugate. -/
def plusInv (h x w : ℝ) := (radius h x w:ℂ) * cis (-x)
def minusInv (h x w : ℝ) := (radius h x w:ℂ) * cis x

def charge (h x w : ℝ) (j : ℕ) := plusInv h x w ^ j - minusInv h x w ^ j

variable {h x w : ℝ}

theorem radius_sq (hh : 0 < h) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+16*h^2*sin x^2) : radius h x w ^ 2 = Bethe.ratio w := by
  unfold radius Bethe.ratio
  field_simp
  linear_combination (w-1)*e

theorem physical_sheet (hh : 0 < h) (hs : sin x ≠ 0) (hw : 0 < w)
    (e : w^2 = 1+16*h^2*sin x^2) : ‖plusInv h x w‖ < 1 ∧ ‖minusInv h x w‖ < 1 := by
  have r := lt_of_le_of_lt (le_abs_self _) (Bethe.ratio_bound hw)
  rw [← radius_sq hh hs hw e] at r
  have a : |radius h x w| < 1 := by nlinarith [sq_abs (radius h x w)]
  simpa [plusInv,minusInv] using a

theorem radius_ne (hh : 0 < h) (hs : sin x ≠ 0)
    (e : w^2 = 1+16*h^2*sin x^2) : radius h x w ≠ 0 := by
  have a : 0 < 16*h^2*sin x^2 := by positivity
  have t : w-1 ≠ 0 := by intro u; rw [sub_eq_zero.mp u] at e; linarith
  exact div_ne_zero t (by positivity)

theorem radius_inv (hh : 0 < h) (hs : sin x ≠ 0)
    (e : w^2 = 1+16*h^2*sin x^2) : (radius h x w)⁻¹ = (w+1)/(4*h*sin x) := by
  rw [← one_div,div_eq_iff (radius_ne hh hs e),radius]
  field_simp
  linarith

theorem zhukovsky (hh : 0 < h) (hs : sin x ≠ 0)
    (e : w^2 = 1+16*h^2*sin x^2) :
    (plusInv h x w)⁻¹ + plusInv h x w = (rapidity x w+I)/(2*h) ∧
    (minusInv h x w)⁻¹ + minusInv h x w = (rapidity x w-I)/(2*h) := by
  have a : ((radius h x w:ℂ))⁻¹ = ((w:ℂ)+1)/(4*h*sin x) := by
    rw [← Complex.ofReal_inv,radius_inv hh hs e]
    push_cast
    rfl
  rw [plusInv,minusInv,mul_inv,mul_inv,a,← Bethe.cis_neg,neg_neg,← Bethe.cis_neg x,
    Bethe.cis_formula,Bethe.cis_formula,cos_neg,sin_neg,rapidity,radius]
  push_cast
  have s := Complex.ofReal_ne_zero.mpr hs
  rw [Complex.ofReal_sin] at s
  have v := Complex.ofReal_ne_zero.mpr hh.ne'
  constructor <;> field_simp <;> ring

theorem charge_formula (h x w : ℝ) (j : ℕ) :
    charge h x w j = (-2*I) * (radius h x w:ℂ)^j * sin ((j:ℝ)*x) := by
  rw [charge,plusInv,minusInv,mul_pow,mul_pow,Bethe.cis_pow,Bethe.cis_pow,mul_neg,
    Bethe.cis_formula,Bethe.cis_formula,cos_neg,sin_neg,Complex.ofReal_neg]
  ring

theorem charge_sign (h x w : ℝ) (j : ℕ) :
    charge h (-x) w j = -(-1:ℂ)^j * charge h x w j := by
  have a : radius h (-x) w = -radius h x w := by simp [radius,div_neg]
  rw [charge_formula,charge_formula,a,mul_neg,sin_neg,Complex.ofReal_neg,Complex.ofReal_neg,
    ← neg_one_mul (radius h x w:ℂ),mul_pow]
  ring

end
end Theory.PlaneWave.BES
