import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential estimates for occupation of the first n levels

The rescaled squared radius is t. On either side of t = 1 the error
is at most (t exp(1-t))ⁿ, by comparing the relevant terms of the
exponential series to those at its edge.
-/
namespace Theory.FermiEdge
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real

def partialExp (n : ℕ) (x : ℝ) := ∑ k ∈ range n, x^k / k.factorial

def occupation (n : ℕ) (t : ℝ) := partialExp n (n*t) * exp (-(n*t))

def rate (t : ℝ) := t * exp (1-t)

theorem rate_lt {t : ℝ} (ht : t ≠ 1) : rate t < 1 := by
  rw [rate, ← neg_sub t, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  simpa only [sub_add_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr ht)

theorem nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ occupation n t :=
  mul_nonneg (sum_nonneg fun _ _ => by positivity) (exp_pos _).le

theorem bounded (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : occupation n t ≤ 1 := by
  rw [occupation, Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact sum_le_exp_of_nonneg (by positivity) n

theorem rate_identity (n : ℕ) (t : ℝ) :
    rate t ^ n = (t^n * exp n) * exp (-(n*t)) := by
  rw [rate, mul_pow, ← Real.exp_natCast_mul, mul_sub, mul_one, sub_eq_add_neg, Real.exp_add, mul_assoc]

theorem outside (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : occupation n t ≤ rate t ^ n := by
  have h0 : 0 ≤ t := zero_le_one.trans ht
  rw [occupation, rate_identity]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) n) (by positivity))
  rw [partialExp, Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_comm (n:ℝ), mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (mem_range.mp hk).le) (by positivity)

theorem series (x : ℝ) : Tendsto (fun m => partialExp m x) atTop (𝓝 (exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

theorem tail (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1) :
    exp (n*t) - partialExp n (n*t) ≤ t^n * exp n := by
  apply le_of_tendsto ((series (n*t)).sub_const (partialExp n (n*t)))
  filter_upwards [eventually_ge_atTop n] with m hm
  change partialExp m (n*t) - _ ≤ _
  rw [partialExp, ← sum_range_add_sum_Ico _ hm, partialExp, add_sub_cancel_left]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) m) (by positivity))
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ k ∈ Ico n m, t^n * ((n:ℝ)^k / k.factorial))
    (sum_le_sum fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) (fun _ _ _ => by positivity))
  rw [mul_comm (n:ℝ), mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 ht (mem_Ico.mp hk).1) (by positivity)

theorem inside (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1) :
    1 - occupation n t ≤ rate t ^ n := by
  rw [occupation, rate_identity]
  have h := mul_le_mul_of_nonneg_right (tail n h0 ht) (exp_pos (-(n*t))).le
  rwa [sub_mul, ← exp_add, add_neg_cancel, Real.exp_zero] at h

theorem decay {t : ℝ} (h0 : 0 ≤ t) (ht : t ≠ 1) :
    Tendsto (fun n : ℕ => rate t ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg h0 (exp_pos _).le) (rate_lt ht)

theorem limit_inside {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) :
    Tendsto (fun n => occupation n t) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub (decay h0 ht.ne)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => sub_le_comm.mp (inside n h0 ht.le)) (fun n => bounded n h0)

theorem limit_outside {t : ℝ} (ht : 1 < t) :
    Tendsto (fun n => occupation n t) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (decay (zero_le_one.trans ht.le) ht.ne') (fun n => nonneg n (zero_le_one.trans ht.le))
    (fun n => outside n ht.le)

end
end Theory.FermiEdge
