import math.RankCharacter

/-!
# Signed rank corrections and their exact remainders

The mth summand starts in degree mn + m(m+1)/2. A change of rank
makes the series telescope. Truncating just after m leaves an
explicit error term at the first omitted degree.
-/
namespace Theory.MatrixOscillator.TraceBasis.Character
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def threshold (n m : ℕ) := n*m + m*(m+1)/2
def stack (n m : ℕ) : Series :=
  X ^ threshold n m * ((-1)^m * ordinary m)
def partialSum (n m : ℕ) : Series := ∑ i ∈ range (m+1), stack n i

theorem threshold_step (n m : ℕ) :
    threshold n (m+1) = n+1 + threshold (n+1) m := by
  unfold threshold
  rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring,Nat.add_mul,Nat.mul_add]
  omega

theorem threshold_rank (n m : ℕ) :
    threshold (n+1) m = threshold n m + m := by unfold threshold; ring

theorem threshold_ge (n m : ℕ) : n < threshold n (m+1) := by
  rw [threshold_step]
  omega

theorem threshold_count (n m : ℕ) : m ≤ threshold n m := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [threshold_step]
    have := ih (n+1)
    omega

theorem stack_zero (n : ℕ) : stack n 0 = 1 := by simp [stack,threshold,ordinary_zero]

theorem stack_rank (n m : ℕ) : stack (n+1) m = X ^ m * stack n m := by
  rw [stack,stack,threshold_rank,pow_add]
  ring

theorem stack_step (n m : ℕ) :
    stack n (m+1) - stack (n+1) (m+1) = -(X ^ (n+1) * stack (n+1) m) := by
  rw [stack_rank,← one_sub_mul,stack,stack,← factor,threshold_step,pow_add,pow_succ (-1)]
  calc
    _ = -(X ^ (n+1) * (X ^ threshold (n+1) m *
          ((-1)^m * (ordinary (m+1) * factor (m+1))))) := by ring
    _ = _ := by rw [ordinary_step]

theorem partial_zero (n : ℕ) : partialSum n 0 = 1 := by simp [partialSum,stack_zero]

theorem partial_succ (n m : ℕ) : partialSum n (m+1) = partialSum n m + stack n (m+1) :=
  sum_range_succ _ _

theorem partial_step (n m : ℕ) :
    partialSum n m =
      partialSum (n+1) m * factor (n+1) + X^(n+1) * stack (n+1) m := by
  induction m with
  | zero => rw [partial_zero,partial_zero,stack_zero,factor]; ring
  | succ m ih =>
    have e := sub_eq_iff_eq_add.mp (stack_step n m)
    rw [partial_succ,ih,e,partial_succ,factor]
    ring

theorem remainder (n m : ℕ) (s : Series) :
    s * partialSum n m =
      s * partialSum (n+1) m * factor (n+1) +
      X ^ threshold n (m+1) * (s * ((-1)^m * ordinary m)) := by
  rw [partial_step,stack,threshold_step,pow_add]
  ring

end
end Theory.MatrixOscillator.TraceBasis.Character
