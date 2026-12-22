import math.TubeGrowth
import math.PacketMoments

/-!
# Moment costs for a chain of clipped insertions

A common polynomial envelope controls all orders at once. Increasing
the moment order by a fixed linear factor absorbs the norms of the
remaining cutoff operators without loss of rapid convergence.
-/
namespace Theory.PacketCost
open TubeGrowth (cost)

open FieldProducts (Packet)

noncomputable section

theorem monotone {M N : ℝ} {d e : ℕ} (p : 1 ≤ M) (q : M ≤ N) (u : d ≤ e) (k : ℕ) :
    cost M d k ≤ cost N e k := by
  have a : 1 ≤ M*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le p (by simp)
  unfold cost
  apply Real.sqrt_le_sqrt
  apply (pow_le_pow_right₀ a (Nat.mul_le_mul_right (k+1) u)).trans
  gcongr

theorem lower {M : ℝ} (m : 1 ≤ M) (d k : ℕ) : 1 ≤ cost M d k := by
  have a : 1 ≤ M*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le m (by simp)
  simpa only [cost,Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_pow₀ a (n := d*(k+1)))

theorem add {C B M N : ℝ} (c : 0 ≤ C) (b : 0 ≤ B) (p : 1 ≤ M) (q : 1 ≤ N)
    (d e k : ℕ) :
    C * cost M d k + B * cost N e k ≤ (C+B)*cost (max M N) (max d e) k := by
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (monotone p (le_max_left _ _) (le_max_left _ _) k) c)
    (mul_le_mul_of_nonneg_left (monotone q (le_max_right _ _) (le_max_right _ _) k) b)

end
end Theory.PacketCost
