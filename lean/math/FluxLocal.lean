import math.FluxOperator
import math.FluxUniform
import math.FluxFarField

/-!
# A fixed-height quantum reading of the two circles

Take the calibrated bulk solution at every allowed position. The
point-hole approximation changes the resulting matrix element by
a quantity tending to zero uniformly in the two charges.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Multipole Filter Topology Metric

def detector (N q : ℕ) (Y : ℝ) (z : ℂ) := Edge.calibrated N q Y (geometry N z)

def point (N q : ℕ) (Y : ℝ) (z : ℂ) := -window q Y (position N z) / (Real.sqrt q:ℂ)

def probe (N k q : ℕ) (Y : ℝ) := transition N k q (detector N q Y)

def focus (N k q : ℕ) (Y : ℝ) := transition N k q (point N q Y)

variable {N q : ℕ} {Y : ℝ}

theorem position_cont (N : ℕ) : Continuous (position N) := by unfold position; fun_prop

theorem positions_closed (hn : 0 < N) : Set.MapsTo (position N) (closed N) positions := by
  intro z hz
  rw [closed,mem_closedBall,dist_zero_right,cutoff] at hz
  rw [mem_positions,position_norm hn,div_le_iff₀ (Real.sqrt_pos.mpr (units_pos hn)),one_mul]
  exact hz.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (cap_lt (cell_pos hn)).le)

theorem detector_eq (hn : 0 < N) (hq : 0 < q) (Y : ℝ) (z : ℂ) :
    detector N q Y z = response (position N z) q Y (cell N) / (Real.sqrt q:ℂ) := by
  rw [detector,geometry,Edge.calibrated,Edge.signal,Edge.standard_eq hn hq,response,cell,
    Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem detector_cont (hn : 0 < N) (hc : cell N ∈ Set.Ioc (0:ℝ) 1)
    (hq : 0 < q) (hy : 0 < Y) : ContinuousOn (detector N q Y) (closed N) := by
  rw [funext (detector_eq hn hq Y)]
  exact ((signal_cont hc q hy).comp (position_cont N).continuousOn
    (positions_closed hn)).div_const _

theorem point_cont (N q : ℕ) (hy : 0 < Y) : Continuous (point N q Y) :=
  (((window_smooth q hy).continuous.comp (position_cont N)).neg).div_const _

theorem focus_uniform (u : 2 ≤ q) (hy : 0 < Y) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, ‖probe N k q Y - focus N k q Y‖ ≤ ε := by
  have hq : 0 < q := by omega
  have c : 0 < ‖(Real.sqrt q:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    positivity
  have t := Metric.tendstoUniformlyOn_iff.mp (uniform_signal u hy) _ (mul_pos he c)
  filter_upwards [eventually_gt_atTop 0,cell_range,t] with N hn hc b
  intro k
  apply stable hn k q he.le (detector_cont hn hc hq hy) (point_cont N q hy).continuousOn
  intro z hz
  rw [detector_eq hn hq,point,← sub_div,norm_div,div_le_iff₀ c,← dist_eq_norm,dist_comm]
  exact (b _ (positions_closed hn (ball_subset_closedBall hz))).le

theorem focus_error (K : ℕ → ℕ) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => probe N (K N) q Y - focus N (K N) q Y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [focus_uniform u hy (ε/2) (half_pos he)] with N h
  rw [dist_zero_right]
  exact (h (K N)).trans_lt (half_lt_self he)

end
end Theory.Droplet.Flux.Position
