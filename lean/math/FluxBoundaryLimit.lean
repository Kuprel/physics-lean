import math.FluxBoundary
import math.FluxConcentration

/-!
# Leading loss from the excluded positions

Each successive drop in the normalized mass is a Poisson weight.
At fixed harmonic order the drop divided by the very last weight
tends to a finite geometric sum, even at maximal charge.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Filter Topology

def factor (b : ℝ) (q : ℕ) := ∑ j ∈ Finset.range q, b^j

variable {b : ℝ} {M : ℕ → ℕ}

theorem factor_succ (b : ℝ) (q : ℕ) : factor b (q+1) = b * factor b q + 1 := by
  rw [factor,Finset.sum_range_succ',factor,Finset.mul_sum,pow_zero]
  simp only [pow_succ']

theorem factor_pos (p : 0 ≤ b) {q : ℕ} (d : 0 < q) : 0 < factor b q :=
  Finset.sum_pos' (fun i _ => pow_nonneg p i)
    ⟨0,Finset.mem_range.mpr d,by simp⟩

theorem radius_limit :
    Tendsto (fun N => radius N / N) atTop (𝓝 1) := by
  apply (show Tendsto (fun N => cap (cell N)^2) atTop (𝓝 1) by
    simpa only [one_pow] using cap_limit.pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [radius,cutoff_sq hn,mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem shift_density (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => ((M N+q:ℕ):ℝ)/N) atTop (𝓝 b) := by
  have c : Tendsto (fun N : ℕ => (q:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_add,add_div,add_zero] using e.add c

theorem ratio_to_radius (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => ((M N+q:ℕ):ℝ)/radius N) atTop (𝓝 b) := by
  have t := (shift_density e q).div radius_limit one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact div_div_div_cancel_right₀ (by positivity : (N:ℝ) ≠ 0) _ _

theorem loss (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => (share N (M N) - share N (M N+q)) / poisson N (M N+q))
      atTop (𝓝 (factor b q)) := by
  induction q with
  | zero => simp [factor]
  | succ q ih =>
    rw [factor_succ]
    apply (((ratio_to_radius e (q+1)).mul ih).add_const 1).congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [← Nat.add_assoc,poisson_step hn (M N+q),Nat.cast_succ]
    have p := poisson_pos hn (M N+q+1)
    have r := radius_pos hn
    field_simp
    linarith [share_drop hn (M N+q)]

theorem fractional_loss (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => (M N:ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => (1-share N (M N+q) / share N (M N)) / poisson N (M N+q))
      atTop (𝓝 (factor b q)) := by
  have t := (loss e q).div (share_limit b₀ b₁ e) one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  have p := share_pos hn (M N)
  simp only [Pi.div_apply]
  field_simp

end
end Theory.Droplet.Flux.Position
