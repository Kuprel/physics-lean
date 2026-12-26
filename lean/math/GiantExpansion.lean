import math.GiantSeries
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The giant-graviton character identity

Prove the signed expansion of arXiv:2402.19452, eq. (1.6), with
the first mode removed from both characters. The series converges
coefficientwise, and every truncation has a sharp validity range.
-/
namespace Theory.MatrixOscillator.TraceBasis.Character
noncomputable section
set_option autoImplicit false
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology
variable {n d m : ℕ}

theorem low_stack (s : Series) (h : d < threshold n m) :
    coeff d (s * stack n m) = 0 := by
  rw [stack,← mul_assoc s,mul_comm s, mul_assoc,coeff_X_pow_mul',ite_eq_right (not_le.mpr h)]

theorem below_first (s : Series) (h : d ≤ n) (m : ℕ) :
    coeff d (s * partialSum n m) = coeff d s := by
  induction m with
  | zero => rw [partial_zero,mul_one]
  | succ m ih =>
    rw [partial_succ,mul_add,map_add,ih,low_stack s (h.trans_lt (threshold_ge n m)),add_zero]

private theorem expansion_aux (k : ℕ) (h : 0 < n) (le : d ≤ n+k)
    (bound : d < threshold n (m+1)) :
    coeff d (free * partialSum n m) = coeff d (finite n) := by
  induction k generalizing n d with
  | zero =>
    have a : d ≤ n := by omega
    rw [below_first free a, stable a]
  | succ k ih =>
    obtain _|n := n
    · omega
    have step := threshold_rank (n+1) (m+1)
    rw [remainder,map_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr bound),add_zero,
      ← rank_step n,multiply_factor,multiply_factor,ih (by omega) (by omega) (by omega)]
    split
    · rw [ih (by omega) (by omega) (by omega)]
    · rfl

theorem exact_through (h : 0 < n) (bound : d < threshold n (m+1)) :
    coeff d (free * partialSum n m) = coeff d (finite n) :=
  expansion_aux d h (by omega) bound

theorem free_constant : constantCoeff free = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,← stable (n := 1) (by omega),finite_one,coeff_zero_one]

theorem ordinary_constant (m : ℕ) : constantCoeff (ordinary m) = 1 := by
  have h := congrArg constantCoeff (ordinary_inverse m)
  rwa [map_mul,constant_denominator,mul_one,map_one] at h

theorem first_error (h : 0 < n) (m : ℕ) :
    coeff (threshold n (m+1)) (free * partialSum n m - finite n) = (-1:ℤ)^m := by
  let j := threshold n (m+1)
  have b : j < threshold n (m+1+1) := by
    rw [threshold_step n (m+1),threshold_rank]
    dsimp [j]
    omega
  have e := exact_through h b
  rw [partial_succ,mul_add,map_add] at e
  rw [map_sub,← e,sub_add_cancel_left,stack,← mul_assoc free,mul_comm free,mul_assoc,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    map_mul,map_mul,free_constant,ordinary_constant,map_pow,map_neg,map_one]
  ring

theorem expansion (h : 0 < n) : HasSum (fun m => free * stack n m) (finite n) := by
  apply (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mpr
  intro d
  rw [← exact_through h (m := d) (show d < threshold n (d+1) from threshold_count n (d+1)),
    partialSum,mul_sum,map_sum]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro m hm
  exact low_stack _ (lt_of_lt_of_le (by simp at hm; omega : d < m) (threshold_count n m))

theorem correction_sum (n : ℕ) : Summable (stack n) := by
  apply (WithPiTopology.summable_iff_summable_coeff ℤ).mpr
  intro d
  refine summable_of_ne_finset_zero (s := range (d+1)) ?_
  intro m hm
  simpa using low_stack 1 (n := n) (d := d) (m := m)
    (lt_of_lt_of_le (by simp at hm; omega) (threshold_count n m))

theorem giant_graviton (h : 0 < n) : finite n = free * ∑' m, stack n m :=
  (expansion h).unique ((correction_sum n).hasSum.mul_left free)

end
end Theory.MatrixOscillator.TraceBasis.Character
