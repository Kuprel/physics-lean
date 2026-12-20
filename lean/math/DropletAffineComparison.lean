import math.DropletAffineSignal
import math.FluxQuantizedTest

/-!
# Centered vacuum calibration and the matrix power

The affine prescription recovers the matrix quadratic light norm.
For growing positive charge density, the two remaining factors are
the nesting cutoff and the top of the matrix projection series.
Both are smaller than each fixed inverse power of the rank.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Filter Topology

variable {N k : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem quadratic_series (t : ℝ) : lightSeries 2 t = 2*(1-t^2) := by
  norm_num [lightSeries,contribution,prefactor,pairs,residual,bareSeries,shifted,
    ladder,Finset.sum_range_succ,Nat.descFactorial,Nat.factorial]
  ring

theorem quadratic_light (n : 2 ≤ N) : lightWeight N 2 = 2*((N:ℝ)^2-1) := by
  have h := light_eq le_rfl n
  rw [quadratic_series,inv_pow] at h
  have v : 0 < N := by omega
  field_simp at h
  linarith

theorem affine_light (n : 2 ≤ N) :
    Affine.standard N ^ 2 = lightWeight N 2 / (N:ℝ)^4 := by
  rw [Affine.standard_sq (by omega),quadratic_light n]

theorem affine_split (h : k ≤ N) (d : 2 ≤ k) :
    ‖Affine.calibrated N k‖^2 = tracePower N k 2 *
      (Flux.Position.share N (N-k+2) / Flux.Position.share N (N-k)) := by
  have n : 0 < N := by omega
  have a : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have z : 0 < (N:ℝ)^2-1 := by nlinarith
  rw [Affine.power n,nested_split h d le_rfl,stepPower,tracePower,Flux.cell,
    ← light_eq le_rfl (d.trans h),quadratic_light (d.trans h)]
  push_cast
  field_simp

theorem affine_cutoff (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (‖Affine.calibrated N (K N)‖^2 - tracePower N (K N) 2))
      atTop (𝓝 0) := by
  have t := (trace_power_limit e (le_rfl : 2 ≤ (2:ℕ))).mul
    (Flux.Position.ratio_rate (sub_nonneg.mpr p.2) (sub_lt_self _ p.1) (deficit_limit h e) 2 r)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [h,(Comparison.growing_charge e p.1).eventually (eventually_ge_atTop 2)]
    with N hn hd
  rw [affine_split hn hd]
  ring

theorem affine_all_orders (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (‖extremal N (K N) 2‖^2 - ‖Affine.calibrated N (K N)‖^2))
      atTop (𝓝 0) := by
  have d := (all_orders h (Comparison.growing_charge e p.1) p.1 e (le_rfl : 2 ≤ (2:ℕ)) r).sub
    (affine_cutoff h p e r)
  simpa only [sub_zero,← mul_sub,sub_sub_sub_cancel_right] using d

theorem affine_restored (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (‖Affine.calibrated N (K N)‖^2 -
      ‖Flux.Position.quantized N (K N) 2‖^2)) atTop (𝓝 ((1-a)^2/2)) := by
  have d := (nested_second h p e (le_rfl : 2 ≤ (2:ℕ))).sub (affine_all_orders h p e 2)
  rw [show secondTerm 2 a = (1-a)^2/2 by norm_num [secondTerm,traceCorrection,genusOne]] at d
  simpa only [sub_zero,← mul_sub,sub_sub_sub_cancel_left] using d

end
end Theory.Giant.Sea.FiniteRank
