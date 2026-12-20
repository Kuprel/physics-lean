import math.DropletShape
import math.DropletHarmonics

/-!
# Calibrating a moment by a boundary wave

The first variation of the ordinary area moment of order p
picks out precisely the p-th Fourier plane of the squared radius.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real intervalIntegral

def point (t : ℝ) := Complex.polarCoord.symm (1,t)

theorem point_norm (t : ℝ) : ‖point t‖ = 1 := by
  rw [point,Complex.norm_polarCoord_symm]
  exact abs_one

theorem point_pow (p : ℕ) (t : ℝ) :
    point t ^ p = (cos (p*t):ℂ) + (sin (p*t):ℂ)*Complex.I := by
  simp only [point,Complex.polarCoord_symm_apply,Complex.ofReal_one,one_mul,Complex.ofReal_cos,
    Complex.ofReal_sin,Complex.cos_add_sin_mul_I_pow,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem period (q : ℕ) (x y : ℝ) : Function.Periodic (wave q x y) (2*π) := by
  intro t
  rw [wave,wave,mul_add,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]

theorem period_point (t : ℝ) : point (t+2*π) = point t := by
  rw [point,point,Complex.polarCoord_symm_apply,Complex.polarCoord_symm_apply]
  simp only [cos_add_two_pi,sin_add_two_pi]

variable {q : ℕ}

theorem circle_projection (hq : 0 < q) (p : ℕ) (x y : ℝ) :
    (∫ t in (-π)..π, (wave q x y t / 2) • point t ^ p) =
      if q = p then (π:ℂ)*(x + y*Complex.I) else 0 := by
  have b : Function.Periodic (fun t => (wave q x y t / 2) • point t ^ p) (2*π) := by
    intro t
    dsimp only
    rw [period q x y t,period_point]
  have u := b.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring,zero_add] at u
  have e (t : ℝ) : (wave q x y t / 2) • point t ^ p =
      ((↑(wave q x y t * wave p 1 0 t):ℂ) + ↑(wave q x y t * wave p 0 1 t)*Complex.I)/4 := by
    rw [point_pow,Complex.real_smul]
    unfold wave
    push_cast
    ring
  have c (r s : ℝ) : Continuous (fun t => (↑(wave q x y t * wave p r s t):ℂ)) :=
    Complex.continuous_ofReal.comp ((wave_cont q x y).mul (wave_cont p r s))
  rw [u,funext e,integral_div,integral_add (c 1 0 |>.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),integral_mul_const,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,orthogonal hq,orthogonal hq]
  split <;> push_cast <;> ring

def moment (p : ℕ) (w : ℝ → ℝ) (s : ℝ) := change (fun z => z^p) w s / (π:ℂ)

theorem moment_derivative (hq : 0 < q) (p : ℕ) (x y : ℝ) :
    HasDerivAt (moment p (wave q x y)) (if q = p then (x:ℂ)+y*Complex.I else 0) 0 := by
  have a := shape (wave_cont q x y) (show Continuous (fun z : ℂ => z^p) by fun_prop)
  apply (a.div_const (π:ℂ)).congr_deriv
  change (∫ t in (-π)..π, (wave q x y t / 2) • point t ^ p) / (π:ℂ) = _
  rw [circle_projection hq]
  split
  · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  simp

end
end Theory.Droplet.Edge
