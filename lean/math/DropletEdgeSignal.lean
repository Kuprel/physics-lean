import math.DropletProjection
import math.DropletWindow

/-!
# The measured field of a perturbed disk

Linearize the positive-height operator itself. The motion in one
plane gives a signal only in the matching multipole. As the height
increases, this signal approaches the ordinary area moment response.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Multipole MeasureTheory Filter Topology
open Real (pi)

def signal (f : ℂ → ℝ) (p : ℕ) (Y : ℝ) :=
  Multipole.reading (Droplet.surface (fun z => (f z:ℂ))) p Y / (pi:ℂ)

def monitor (p : ℕ) (Y : ℝ) (w : ℝ → ℝ) (s : ℝ) :=
  signal (ink (perturb w s)) p Y

variable {Y : ℝ} {q : ℕ}

theorem monitor_eq (p : ℕ) (hy : 0 < Y) {w : ℝ → ℝ} (c : Continuous w) (s : ℝ) :
    monitor p Y w s = change (window p Y) w s / (pi:ℂ) := by
  have d : Continuous (perturb w s) := continuous_const.add (continuous_const.mul c)
  have a : Integrable (fun z => (ink (perturb w s) z:ℂ)) :=
    Complex.ofRealCLM.integrable_comp (ink_integrable d)
  rw [monitor,signal,axis_formula a _ hy,change]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [window,Complex.real_smul]
  ring

theorem monitor_derivative (hq : 0 < q) (p : ℕ) (hy : 0 < Y) (x y : ℝ) :
    HasDerivAt (monitor p Y (wave q x y))
      (if q = p then (damping p Y 1:ℂ) * (x + y*Complex.I) else 0) 0 := by
  have v := shape (wave_cont q x y) (window_continuous p hy)
  rw [funext (monitor_eq p hy (wave_cont q x y))]
  apply (v.div_const (pi:ℂ)).congr_deriv
  have e (t : ℝ) : (wave q x y t / 2) • window p Y (Complex.polarCoord.symm (1,t)) =
      (damping p Y 1:ℂ) * ((wave q x y t / 2) • point t ^ p) := by
    change (wave q x y t / 2) • window p Y (point t) = _
    rw [window,damping,damping,point_norm,norm_one,Complex.real_smul,Complex.real_smul]
    ring
  rw [funext e,intervalIntegral.integral_const_mul,circle_projection hq]
  split
  · rw [mul_left_comm,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  simp

theorem monitor_limit (hq : 0 < q) (p : ℕ) (x y : ℝ) :
    Tendsto (fun Y => deriv (monitor p Y (wave q x y)) 0) atTop
      (𝓝 (deriv (moment p (wave q x y)) 0)) := by
  rw [(moment_derivative hq p x y).deriv]
  by_cases e : q = p
  · subst p
    rw [ite_eq_left rfl]
    have k := ((Complex.continuous_ofReal.tendsto _).comp (damping_limit q 1)).mul_const
      ((x:ℂ)+y*Complex.I)
    rw [Complex.ofReal_one,one_mul] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with Y hY
    rw [(monitor_derivative hq _ hY x y).deriv,ite_eq_left rfl]
    rfl
  rw [ite_eq_right e]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [(monitor_derivative hq _ hY x y).deriv,ite_eq_right e]

end
end Theory.Droplet.Edge
