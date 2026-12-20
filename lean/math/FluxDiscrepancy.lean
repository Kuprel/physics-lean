import math.FluxFactorization
import math.FluxOrbit

/-!
# Finite-rank disagreement with a classical circular hole

Compare at the actual density k/N on each side, so no approximation
to a rounded charge enters the residual. The first difference comes
from the q distinct steps. The next comparison removes exactly this
change, leaving a correction from the vacuum light norm.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Filter Topology

def firstTerm (q : ℕ) (a : ℝ) := ((q:ℝ)+1)/2 * (1-a)^(q-1)
def secondTerm (q : ℕ) (a : ℝ) := -((1-a)^q/q)/q * traceCorrection q

variable {N k q : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem light_shift (u : 2 ≤ q) (d : q ≤ N) (k : ℕ) :
    tracePower N k q - stepPower N k q =
      -tracePower N k q / q * (lightWeight N q / (N:ℝ)^q - q) := by
  have b := light_pos u d
  have n : 0 < N := by omega
  rw [tracePower,stepPower,Flux.cell,← light_eq u d]
  field_simp
  ring

theorem step_rate (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ) * (tracePower N (K N) q - stepPower N (K N) q))
      atTop (𝓝 0) := by
  have t := (((trace_power_limit e u).neg.div_const (q:ℝ)).mul (trace_limit u)).mul spacing_limit
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop q] with N hn
  have n : 0 < N := by omega
  rw [light_shift u hn]
  field_simp

theorem step_second (h : ∀ᶠ N in atTop, K N ≤ N) (p : 0 < a)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (‖extremal N (K N) q‖^2 - stepPower N (K N) q))
      atTop (𝓝 (secondTerm q a)) := by
  have t := (all_orders h (Comparison.growing_charge e p) p e u 2).add
    (((trace_power_limit e u).neg.div_const (q:ℝ)).mul (trace_limit u))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop q] with N hn
  rw [show ‖extremal N (K N) q‖^2 - stepPower N (K N) q =
      ‖extremal N (K N) q‖^2 - tracePower N (K N) q +
      (tracePower N (K N) q - stepPower N (K N) q) by ring,light_shift u hn]
  ring

theorem step_first (h : ∀ᶠ N in atTop, K N ≤ N) (p : 0 < a)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ) * (‖extremal N (K N) q‖^2 - stepPower N (K N) q))
      atTop (𝓝 0) := by
  have t := (all_orders h (Comparison.growing_charge e p) p e u 1).add (step_rate e u)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with N
  ring

theorem classical_step (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ) * (stepPower N (K N) q -
      Flux.circularPower N q ((K N:ℝ)/N))) atTop (𝓝 (firstTerm q a)) := by
  have t := (((Flux.shape_limit u).pow 2).div_const (q:ℝ)).mul (scaled_rate e q)
  have d : (1:ℝ)^2/q * (triangle q * (1-a)^(q-1)) = firstTerm q a := by
    rw [triangle,firstTerm]
    field_simp
  rw [d] at t
  apply t.congr'
  filter_upwards with N
  rw [stepPower,numerator,Flux.circularPower,radiusSq]
  ring

theorem leading_difference (h : ∀ᶠ N in atTop, K N ≤ N) (p : 0 < a)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q)
    {D : ℕ → ℂ → ℝ} (b : ∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((K N:ℝ)/N) (D N)) :
    Tendsto (fun N : ℕ => (N:ℝ) * (‖extremal N (K N) q‖^2 - ‖Flux.far (D N) N q‖^2))
      atTop (𝓝 (firstTerm q a)) := by
  have t := (step_first h p e u).add (classical_step e u)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [b,eventually_gt_atTop 0] with N v n
  rw [Flux.far_power n (by omega) v]
  ring

theorem strictly_larger (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioo (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q)
    {D : ℕ → ℂ → ℝ} (b : ∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((K N:ℝ)/N) (D N)) :
    ∀ᶠ N in atTop, ‖Flux.far (D N) N q‖ < ‖extremal N (K N) q‖ := by
  have d : 0 < firstTerm q a := by
    have := sub_pos.mpr p.2
    unfold firstTerm
    positivity
  filter_upwards [(leading_difference h p.1 e u b).eventually (lt_mem_nhds d)] with N v
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (sub_pos.mp (pos_of_mul_pos_right v (Nat.cast_nonneg _)))

end
end Theory.Giant.Sea.FiniteRank
