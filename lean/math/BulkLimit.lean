import math.VacuumDisk
import math.DropletEquation

/-!
# Uniform bulk limit of the filled states

All seven quantities entering the scalar equation converge uniformly
on each region y ≥ ε > 0. The estimate for the scalar itself is
explicit for every positive rank and height.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Topology Real FermiEdge

theorem edge_limit : Tendsto deficit atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => √(2 * n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have g := deficit_limit.div_atTop h
  refine g.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity)

variable {k : Kernel} {n : ℕ} {y : ℝ}

theorem bulk_estimate (hk : Control k) (hn : n ≠ 0) (a b : ℝ) (hy : 0 < y)
    {C : ℝ} (hC : ∀ s t, |k s t y| ≤ C) :
    |integrate k (scaled n) a b y - integrate k black a b y| ≤ 2 * C * deficit n := by
  have hi := scaled_integrable hn
  have hd : Integrable (fun z => scaled n z - black z) := hi.sub black_integrable
  rw [integrate, integrate, ← smul_sub, ← integral_sub
    (hk.integrable hi a b hy) (hk.integrable black_integrable a b hy),
    smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
  have h : |∫ z, entry k a b y z • scaled n z - entry k a b y z • black z| ≤
      ∫ z, C * |scaled n z - black z| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hd.abs.const_mul C) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, ← smul_sub, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
  rw [integral_const_mul, l1_error hn] at h
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr pi_pos).le).trans_eq ?_
  field_simp

theorem scalar_estimate (hn : n ≠ 0) (x : ℂ) (hy : 0 < y) :
    |extend (scaled n) x y - extend black x y| ≤ 2 / (y^2 * √(2 * π * n)) := by
  rw [← at_point, ← at_point]
  refine (bulk_estimate control_base hn _ _ hy (fun s t => bound_base s t hy)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (deficit_bound hn) (by positivity : 0 ≤ 2 * (1/y^2)))
  exact le_of_eq (by ring)

def above (ε : ℝ) := {p : ℂ × ℝ | ε ≤ p.2}

def reading (k : Kernel) (f : ℂ → ℝ) (p : ℂ × ℝ) :=
  integrate k f p.1.re p.1.im p.2

theorem uniform_bulk (hk : Control k) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun m => reading k (scaled m)) (reading k black) atTop (above ε) := by
  obtain ⟨C,hC⟩ := hk.bound ε hε
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have h := edge_limit.const_mul (2*C)
  rw [mul_zero] at h
  filter_upwards [eventually_ne_atTop 0, h.eventually (gt_mem_nhds hδ)] with m hm hd
  rintro ⟨x,y⟩ (hy : ε ≤ y)
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (bulk_estimate hk hm x.re x.im (hε.trans_le hy) (fun s t => hC s t y hy)) hd

theorem vacuum_limit {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun m p => extend (scaled m) p.1 p.2)
      (fun p => extend black p.1 p.2) atTop (above ε) := by
  have e (f : ℂ → ℝ) : reading base f = fun p => extend f p.1 p.2 :=
    funext fun p => at_point f p.1 p.2
  simpa only [e] using uniform_bulk control_base hε

theorem vacuum_pde (hn : n ≠ 0) : Solves (surface (scaled n)) := solves (scaled_integrable hn)

theorem disk_pde : Solves (surface black) := solves black_integrable

end
end Theory.Droplet
