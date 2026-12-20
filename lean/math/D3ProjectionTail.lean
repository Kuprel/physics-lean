import math.D3Scaling
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Recursing through the norm of a projected column

Pascal's identity reduces the traceless norm ratio to a geometric
factor and a signed top term. At positive limiting density that
term beats every fixed power of the rank.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset Filter Topology

def partialBinomial (m k : ℕ) (x : ℝ) :=
  ∑ r ∈ range (k+1), x^r * ((m+r).choose r:ℝ)

def topTerm (N k : ℕ) := (-(N:ℝ)⁻¹)^k * ((N+1).choose k:ℝ)

theorem next_binomial (m k : ℕ) (x : ℝ) :
    partialBinomial m (k+1) x =
      partialBinomial (m+1) (k+1) x - x * partialBinomial (m+1) k x := by
  unfold partialBinomial
  rw [sum_range_succ' _ (k+1),sum_range_succ' _ (k+1),mul_sum,add_sub_right_comm,
    ← sum_sub_distrib]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [show m+1+(r+1) = (m+(r+1))+1 by omega,Nat.choose_succ_succ',
    show m+1+r = m+(r+1) by omega,Nat.cast_add,pow_succ]
  ring

theorem partial_value (N k : ℕ) :
    retained N k = partialBinomial (N-k) k (-(N:ℝ)⁻¹) := by
  unfold retained partialBinomial
  apply sum_congr rfl
  intro r _
  rw [as_choose,neg_pow ((N:ℝ)⁻¹),inv_pow,div_eq_mul_inv]
  ring

variable {N k : ℕ}

theorem retained_step (h : k+1 ≤ N) :
    retained N (k+1) = (1+(N:ℝ)⁻¹)*retained N k + topTerm N (k+1) := by
  rw [partial_value,partial_value,next_binomial,show N-(k+1)+1 = N-k by omega]
  have d : partialBinomial (N-k) (k+1) (-(N:ℝ)⁻¹) =
      partialBinomial (N-k) k (-(N:ℝ)⁻¹) + topTerm N (k+1) := by
    rw [partialBinomial,sum_range_succ,show N-k+(k+1) = N+1 by omega]
    rfl
  rw [d]
  ring

theorem top_bound (hn : 0 < N) (k : ℕ) :
    ‖topTerm N k‖ ≤ (2:ℝ)^k / k.factorial := by
  rw [topTerm,norm_mul,norm_pow,norm_neg,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k (N+1)) (by positivity))
  rw [← mul_div_assoc,← mul_pow]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ))]
  push_cast
  linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]

theorem polynomial_le (k m : ℕ) :
    (k:ℝ)^m * 2^k ≤ (2^m * 2:ℝ)^k := by
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  have v : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v m) (by positivity)

theorem top_negligible {K : ℕ → ℕ} {a : ℝ} (h : 0 < a)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (m : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^m * topTerm N (K N)) atTop (𝓝 0) := by
  have g : Tendsto K atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (e.pos_mul_atTop h tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  have f := (Real.summable_pow_div_factorial (2^m * 2)).tendsto_atTop_zero.comp g
  have d := ((e.inv₀ h.ne').pow m).mul f
  rw [mul_zero] at d
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ d
  filter_upwards [eventually_gt_atTop 0,g.eventually (eventually_gt_atTop 0)] with n hn hk
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^m)]
  apply le_trans (mul_le_mul_of_nonneg_left (top_bound hn _) (by positivity))
  simp only [Function.comp_apply,inv_div]
  have s := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (polynomial_le (K n) m)
      (Nat.cast_nonneg (α := ℝ) (K n).factorial))
    (by positivity : 0 ≤ ((n:ℝ)/K n)^m)
  apply le_trans _ s
  exact le_of_eq (by rw [div_pow]; field_simp)

end
end Theory.Giant.Sea
