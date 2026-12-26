import math.DropletCellSignal
import math.FluxQuantizedTest

/-!
# Compare the vacuum scales and the transition powers

The occupied commutator trace and independent translation rule
give the same vacuum scale as the traceless matrix projection.
Two finite-rank effects remain in the transition. Each decays
faster than every fixed inverse power at positive charge density.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Filter Topology

variable {N k q : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem cell_total (N q : ℕ) : Cell.total (Cell.filled N) q = bare N q := by
  rcases q.eq_zero_or_pos with e|d
  · rw [e,(Cell.filling N).count,bare,ite_eq_left rfl]
  rw [(Cell.filling N).occupied_trace d,bare,ite_eq_right d.ne']

theorem cell_weight (N q : ℕ) : Cell.centered N q = lightWeight N q := by
  rw [Cell.centered,Cell.shift,lightWeight]
  apply Finset.sum_congr rfl
  intro r _
  rw [cell_total,neg_pow,inv_pow]
  ring

theorem cell_series (u : 2 ≤ q) (h : q ≤ N) :
    Cell.centered N q / (N:ℝ)^q = lightSeries q (Flux.cell N) := by
  rw [cell_weight,Flux.cell,light_eq u h]

theorem cell_split (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    ‖Cell.reading N k q‖^2 = tracePower N k q *
      (Flux.Position.share N (N-k+q) / Flux.Position.share N (N-k)) := by
  rw [Cell.power u (d.trans h),cell_series u (d.trans h),nested_split h d u,
    tracePower,stepPower]
  field_simp

theorem cell_cutoff (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) (r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (‖Cell.reading N (K N) q‖^2 - tracePower N (K N) q))
      atTop (𝓝 0) := by
  have t := (trace_power_limit e u).mul
    (Flux.Position.ratio_rate (sub_nonneg.mpr p.2) (sub_lt_self _ p.1) (deficit_limit h e) q r)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [h,(Comparison.growing_charge e p.1).eventually (eventually_ge_atTop q)]
    with N hn hd
  rw [cell_split hn hd u]
  ring

theorem cell_all_orders (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) (r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (‖extremal N (K N) q‖^2 - ‖Cell.reading N (K N) q‖^2))
      atTop (𝓝 0) := by
  have d := (all_orders h (Comparison.growing_charge e p.1) p.1 e u r).sub
    (cell_cutoff h p e u r)
  simpa only [sub_zero,← mul_sub,sub_sub_sub_cancel_right] using d

end
end Theory.Giant.Sea.FiniteRank
