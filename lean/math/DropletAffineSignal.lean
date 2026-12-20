import math.DropletAffineModel
import math.FluxQuantized
import math.FluxOperator

/-!
# The centered quadratic reading in affine vacuum units

Subtract the square of the dipole in both the measured moment and
its vacuum calibration. The centered two-circle family has zero
dipole at every allowed displacement. The vacuum subtraction,
however, changes the scale of an order-two excitation.
-/
namespace Theory.Droplet.Affine
noncomputable section
set_option autoImplicit false
open Flux.Position MeasureTheory
open Real (pi)

def quadrupole (f : ℂ → ℝ) :=
  (∫ z : ℂ, f z • z^2) / (pi:ℂ) - (Flux.dipole f / (pi:ℂ))^2

def monitor (N : ℕ) (z : ℂ) := quadrupole (geometry N z) / (standard N:ℂ)

def calibrated (N k : ℕ) := transition N k 2 (monitor N)

def scale (N : ℕ) := Edge.standard N 2 / standard N

variable {N : ℕ}

theorem monitor_eq (hn : 0 < N) (z : ℂ) : monitor N z = (scale N:ℂ) * symbol N 2 z := by
  rw [monitor,quadrupole,geometry,Flux.centered (Flux.cell_pos hn),zero_div,
    zero_pow (by decide : 2 ≠ (0:ℕ)),sub_zero,symbol,geometry,Flux.far,scale,Complex.ofReal_div]
  have v := Complex.ofReal_ne_zero.mpr (Edge.standard_pos hn (by decide : 0 < (2:ℕ))).ne'
  field_simp

theorem calibrated_eq (hn : 0 < N) (k : ℕ) :
    calibrated N k = (scale N:ℂ) * quantized N k 2 := by
  rw [calibrated,quantized,transition_pair hn,transition_pair hn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [monitor_eq hn,mul_assoc]

theorem scale_sq (hn : 0 < N) :
    scale N^2 = (N:ℝ)^2 / ((N:ℝ)^2 - 1) := by
  rw [scale,div_pow,standard_sq hn,Edge.standard_eq hn (by decide),div_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  rw [div_div_eq_mul_div]
  field_simp

theorem power (hn : 0 < N) (k : ℕ) :
    ‖calibrated N k‖^2 = ((N:ℝ)^2 / ((N:ℝ)^2-1)) * ‖quantized N k 2‖^2 := by
  rw [calibrated_eq hn,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,scale_sq hn]

end
end Theory.Droplet.Affine
