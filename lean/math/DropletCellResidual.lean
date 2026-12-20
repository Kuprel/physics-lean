import math.DropletCellComparison
import math.D3ProjectionExponential
import math.FluxBoundaryRate

/-!
# Which finite-rank effect survives in the leading error?

At every positive limiting charge density the last matrix
projection terms are negligible compared with one omitted
boundary weight. The geometric sum of the last q weights gives
the leading error, including at maximal charge after rescaling.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Flux.Position Filter Topology

def powerError (N k q : ℕ) := ‖extremal N k q‖^2 - ‖Cell.reading N k q‖^2

def boundaryWeight (N k q : ℕ) := poisson N (N-k+q)

def relativeError (N k q : ℕ) := powerError N k q / tracePower N k q

variable {N k q : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem trace_power_pos (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) : 0 < tracePower N k q := by
  have n : 0 < N := by omega
  have s := Flux.cell_pos n
  have t : Flux.cell N / (1+Flux.cell N) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have r := sub_pos.mpr (pow_lt_one₀ (by positivity) t (by omega : q-1 ≠ 0))
  have f := Flux.outer_pos s.le
  have l := Cell.positive u (d.trans h)
  rw [tracePower,numerator,Flux.shapeFactor,scaled_eq n h,← cell_series u (d.trans h)]
  positivity

theorem relative_split (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    relativeError N k q = (correction N k q - 1) +
      (1 - Flux.Position.share N (N-k+q) / Flux.Position.share N (N-k)) := by
  rw [relativeError,powerError,exact_split h d u,cell_split h d u,← mul_sub,
    mul_div_cancel_left₀ _ (trace_power_pos h d u).ne']
  ring

theorem boundary_rate (h : ∀ᶠ N in atTop, K N ≤ N) (p : 0 < a)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 0 < q) :
    Tendsto (fun N => Real.log (boundaryWeight N (K N) q)/N) atTop (𝓝 (-rate (1-a))) :=
  poisson_rate (sub_lt_self _ p) (.of_forall fun _ => by omega) (shift_density (deficit_limit h e) q)

theorem projection_smaller (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 0 < q) :
    Tendsto (fun N => (correction N (K N) q - 1)/boundaryWeight N (K N) q)
      atTop (𝓝 0) := by
  have b := (rate_bounds (show 1-a ∈ Set.Ico (0:ℝ) 1 from
    ⟨sub_nonneg.mpr p.2,sub_lt_self _ p.1⟩)).2
  have t := projection_exponential h (Comparison.growing_charge e p.1) p.1 e 2 q
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp t)
  filter_upwards [eventually_gt_atTop 0,(boundary_rate h p.1 e u).eventually
    (lt_mem_nhds (show -2 < -rate (1-a) by linarith))] with N n g
  have w : 0 < boundaryWeight N (K N) q := poisson_pos n _
  have r := (lt_div_iff₀ (by positivity : 0 < (N:ℝ))).mp g
  rw [norm_div,norm_mul,Real.norm_of_nonneg w.le,Real.norm_of_nonneg (Real.exp_pos _).le,
    div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_inv,Real.log_exp]
  linarith

theorem boundary_dominates (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N => relativeError N (K N) q / boundaryWeight N (K N) q)
      atTop (𝓝 (Flux.Position.factor (1-a) q)) := by
  have t := (projection_smaller h p e (by omega : 0 < q)).add
    (fractional_loss (sub_nonneg.mpr p.2) (sub_lt_self _ p.1) (deficit_limit h e) q)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [h,(Comparison.growing_charge e p.1).eventually (eventually_ge_atTop q)]
    with N hn d
  rw [relative_split hn d u,add_div,boundaryWeight]

end
end Theory.Giant.Sea.FiniteRank
