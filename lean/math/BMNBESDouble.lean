import math.BMNBESOrdered
import math.BMNBESTriangle

/-!
# The full complex Fourier charge expansion at opposite momenta
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real
open Complex (I)

/-- Equations (4.2) and (4.3) of Vieira and Volin, starting both indices at one. -/
def terms (h x y w : ℝ) (p : ℕ × ℕ) := ordered h x y w (p.1+1) (p.2+1)

variable {h x w : ℝ}

theorem terms_even (h x y w : ℝ) (p : ℕ × ℕ) (m : ℕ) (e : p.1+p.2 = 2*m) :
    terms h x y w p = 0 := by
  rw [terms,ordered,fourier_even (m+1) (by omega)]
  simp

theorem reversed (h x y w : ℝ) (p : ℕ × ℕ) :
    terms h y x w p.swap = -terms h x y w p := by
  simp only [terms,ordered,Prod.fst_swap,Prod.snd_swap,fourier_swap h (p.1+1) (p.2+1),
    Complex.ofReal_neg]
  ring

theorem charge_energy (hh : 0 < h) (hs : sin x ≠ 0) (w : ℝ) :
    (2*w:ℂ) = 2 + 2*h*I*(charge h x w 1 + charge h (-x) w 1) := by
  rw [charge_sign,charge_formula,radius]
  norm_num only [Nat.cast_one,one_mul,pow_one,neg_neg,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
  have s := Complex.ofReal_ne_zero.mpr hs
  have v := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end
end Theory.PlaneWave.BES
