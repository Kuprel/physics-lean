import math.DropletCellResidual

/-!
# Sign and sharp exponential rate of the power mismatch

The leading coefficient is positive at every fixed order. The
rising factorial carries only polynomial dependence, even at
maximal charge. This yields the rate of the unscaled power error.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Flux.Position Filter Topology Real

variable {N k q : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem step_pos (n : 0 < N) (h : k ≤ N) (q : ℕ) : 0 < scaled N k q := by
  rw [scaled_eq n h]
  positivity

theorem step_log (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N : ℕ => log (scaled N (K N) q) / N) atTop (𝓝 0) := by
  have d : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := d.const_mul (-(q:ℝ))
  rw [mul_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b
    ((scaled_limit e q).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
  · filter_upwards [h,eventually_gt_atTop 0] with N v n
    have l := log_nonneg (show (1:ℝ) ≤ (↑((N-K N+1).ascFactorial q):ℝ) by
      exact_mod_cast Nat.ascFactorial_pos _ _)
    rw [scaled_eq n v,log_div (by positivity) (by positivity),log_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  filter_upwards [h,eventually_gt_atTop 0] with N v n
  exact div_le_div_of_nonneg_right (log_le_self (step_pos n v q).le) (by positivity)

theorem cell_leading (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N => powerError N (K N) q / (scaled N (K N) q * boundaryWeight N (K N) q))
      atTop (𝓝 (Flux.Position.factor (1-a) q / q)) := by
  have t := (boundary_dominates h p e u).mul
    (((Flux.shape_limit u).pow 2).div (series_limit u) (by positivity))
  rw [one_pow,← mul_div_assoc,mul_one] at t
  apply t.congr'
  filter_upwards [h,(Comparison.growing_charge e p.1).eventually (eventually_ge_atTop q)]
    with N hn d
  have r := (trace_power_pos hn d u).ne'
  simp only [Pi.div_apply,relativeError]
  rw [show Flux.shapeFactor (Flux.cell N) q ^ 2 / lightSeries q (Flux.cell N) =
    tracePower N (K N) q / scaled N (K N) q by
      rw [tracePower,numerator,mul_div_right_comm,mul_div_cancel_right₀ _
        (step_pos (by omega) hn q).ne']]
  field_simp

theorem cell_eventually_below (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    ∀ᶠ N in atTop, ‖Cell.reading N (K N) q‖^2 < ‖extremal N (K N) q‖^2 := by
  have z : 0 < Flux.Position.factor (1-a) q / q :=
    div_pos (Flux.Position.factor_pos (sub_nonneg.mpr p.2) (by omega)) (by positivity)
  filter_upwards [h,eventually_gt_atTop 0,(cell_leading h p e u).eventually (lt_mem_nhds z)]
    with N v n b
  have w : 0 < boundaryWeight N (K N) q := poisson_pos n _
  exact sub_pos.mp ((div_pos_iff_of_pos_right (mul_pos (step_pos n v q) w)).mp b)

theorem cell_rate (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N => log (powerError N (K N) q)/N) atTop (𝓝 (-rate (1-a))) := by
  have z : 0 < Flux.Position.factor (1-a) q / q :=
    div_pos (Flux.Position.factor_pos (sub_nonneg.mpr p.2) (by omega)) (by positivity)
  have r := ((cell_leading h p e u).log z.ne').div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := (r.add (step_log h e q)).add (boundary_rate h p.1 e (by omega : 0 < q))
  rw [zero_add,zero_add] at t
  apply t.congr'
  filter_upwards [h,eventually_gt_atTop 0,cell_eventually_below h p e u] with N v n b
  have w : 0 < boundaryWeight N (K N) q := poisson_pos n _
  have l := step_pos n v q
  have d : 0 < powerError N (K N) q := sub_pos.mpr b
  rw [log_div d.ne' (mul_pos l w).ne',log_mul l.ne' w.ne']
  ring

end
end Theory.Giant.Sea.FiniteRank
