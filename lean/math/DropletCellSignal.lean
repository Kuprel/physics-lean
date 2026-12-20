import math.DropletCellQuadratic
import math.DropletAffineSignal

/-!
# Far-field reading in centered vacuum units

Use the same quantized hole and the same nested domain at all
orders. Replace the linearized edge norm by the centered vacuum
norm. The geometry already has vanishing dipole.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Flux.Position MeasureTheory
open Real (pi)

def momentSymbol (N q : ℕ) (z : ℂ) :=
  ((∫ u : ℂ, geometry N z u • u^q) / (pi:ℂ)) / (standard N q:ℂ)

def reading (N k q : ℕ) := transition N k q (momentSymbol N q)

def scale (N q : ℕ) := Edge.standard N q / standard N q

variable {N q : ℕ}

theorem moment_eq (n : 0 < N) (p : 0 < q) (z : ℂ) :
    momentSymbol N q z = (scale N q:ℂ) * symbol N q z := by
  rw [momentSymbol,symbol,Flux.far,scale,Complex.ofReal_div]
  have b := Complex.ofReal_ne_zero.mpr (Edge.standard_pos n p).ne'
  field_simp

theorem reading_eq (n : 0 < N) (p : 0 < q) (k : ℕ) :
    reading N k q = (scale N q:ℂ) * quantized N k q := by
  rw [reading,quantized,transition_pair n,transition_pair n,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [moment_eq n p,mul_assoc]

theorem quadratic_agreement (h : 2 ≤ N) (k : ℕ) :
    reading N k 2 = Affine.calibrated N k := by
  have n : 0 < N := by omega
  rw [reading_eq n (by decide),Affine.calibrated_eq n,scale,affine h,Affine.scale]

theorem scale_sq (d : 2 ≤ q) (h : q ≤ N) :
    scale N q ^ 2 = (q:ℝ) / (centered N q / (N:ℝ)^q) := by
  have n : 0 < N := by omega
  rw [scale,div_pow,standard_sq (d.trans h),Edge.standard_eq n (by omega),
    div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem power (d : 2 ≤ q) (h : q ≤ N) (k : ℕ) :
    ‖reading N k q‖^2 =
      (q:ℝ) / (centered N q / (N:ℝ)^q) * ‖quantized N k q‖^2 := by
  rw [reading_eq (by omega) (by omega),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,scale_sq d h]

end
end Theory.Droplet.Cell
