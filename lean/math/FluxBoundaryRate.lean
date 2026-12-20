import math.FluxBoundaryLimit
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Logarithmic rate of an individual boundary weight

The order j may remain bounded or grow sublinearly. Uniform
bounds on the logarithmic error in Stirling's formula cover the
endpoint j/N → 0 in the same calculation.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Filter Topology Real Stirling

def rate (b : ℝ) := 1 - b + b * log b

def remainder (j : ℕ) := log (stirlingSeq j) + 1/2 * log (2*j)

variable {N j : ℕ} {J : ℕ → ℕ} {b : ℝ}

theorem rate_bounds (h : b ∈ Set.Ico (0:ℝ) 1) : rate b ∈ Set.Ioc (0:ℝ) 1 := by
  constructor
  · unfold rate
    linarith [self_sub_one_lt_mul_log h.1 h.2.ne]
  have d := mul_nonpos_of_nonneg_of_nonpos h.1 (log_nonpos h.1 h.2.le)
  unfold rate
  linarith [h.1]

theorem remainder_bounds (d : 0 < j) (h : j ≤ N) :
    1 - 12⁻¹ - log 2 / 2 ≤ remainder j ∧
    remainder j ≤ log (stirlingSeq 1) + 1/2 * log (2*N) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  have a : (1:ℝ) ≤ (↑(m+1:ℕ):ℝ) := by exact_mod_cast d
  constructor
  · apply le_trans (log_stirlingSeq_bounded_by_constant m)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
  exact add_le_add (log_stirlingSeq'_antitone (Nat.zero_le m))
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))) (by norm_num))

theorem remainder_small (h : ∀ᶠ N in atTop, 0 < J N ∧ J N ≤ N) :
    Tendsto (fun N : ℕ => remainder (J N)/N) atTop (𝓝 0) := by
  have c (a : ℝ) : Tendsto (fun N : ℕ => a/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have z : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := (c (log (stirlingSeq 1))).add (((c (log 2)).add z).const_mul (1/2))
  simp only [zero_add,mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (c (1 - 12⁻¹ - log 2 / 2)) t ?_ ?_
  · filter_upwards [h] with N w
    exact div_le_div_of_nonneg_right (remainder_bounds w.1 w.2).1 (by positivity)
  filter_upwards [h,eventually_gt_atTop 0] with N w hn
  have d := div_le_div_of_nonneg_right (remainder_bounds w.1 w.2).2 (Nat.cast_nonneg (α:=ℝ) N)
  rw [log_mul (by norm_num) (by positivity)] at d
  apply d.trans_eq
  ring

theorem poisson_log (n : 0 < N) (p : 0 < j) :
    log (poisson N j) / N =
      -(radius N / N) + (j:ℝ)/N * log (radius N/N) - (j:ℝ)/N * log ((j:ℝ)/N) +
      (j:ℝ)/N - remainder j / N := by
  have x := radius_pos n
  rw [poisson,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow,remainder,log_stirlingSeq_formula,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),log_exp]
  ring

theorem poisson_rate (p : b < 1) (h : ∀ᶠ N in atTop, 0 < J N)
    (e : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 b)) :
    Tendsto (fun N => log (poisson N (J N)) / N) atTop (𝓝 (-rate b)) := by
  have d : ∀ᶠ N in atTop, 0 < J N ∧ J N ≤ N := by
    filter_upwards [h,e.eventually (gt_mem_nhds p),eventually_gt_atTop 0] with N a v hn
    exact ⟨a,Nat.cast_le.mp ((div_lt_one (by positivity : 0 < (N:ℝ))).mp v).le⟩
  have t := (((radius_limit.neg.add (e.mul (radius_limit.log one_ne_zero))).sub
    ((continuous_mul_log.tendsto b).comp e)).add e).sub (remainder_small d)
  rw [log_one,mul_zero,show -1+(0:ℝ)-b*log b+b-0 = -rate b by unfold rate; ring] at t
  apply t.congr'
  filter_upwards [h,eventually_gt_atTop 0] with N w hn
  exact (poisson_log hn w).symm

end
end Theory.Droplet.Flux.Position
