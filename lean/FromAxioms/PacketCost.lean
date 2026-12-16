import FromAxioms.TubeGrowth
import FromAxioms.PacketMoments

/-!
# Moment costs for a chain of clipped insertions

A common polynomial envelope controls all orders at once. Increasing
the moment order by a fixed linear factor absorbs the norms of the
remaining cutoff operators without loss of rapid convergence.
-/
namespace FromAxioms.PacketCost
open TubeGrowth (cost)
open BulkState (state)
open FieldProducts (Packet obs)
open SmearFourth (Weak)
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

variable {t : ℝ} (ht : Weak t)

theorem order (m : Packet) (a : ℕ) (V : ℝ) (v : 0 ≤ V) :
    ∃ C M : ℝ, ∃ d : ℕ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ k : ℕ,
      Real.sqrt (state ht ((obs ht m^((a*(k+1)+1)*2))^2) + V) ≤ C * cost M d k := by
  obtain ⟨L,N,l,p,w⟩ := PacketMoments.packet ht m
  let M := N*((a+1:ℝ)*2)
  let d := m.length*((a+1)*2)
  have q : 1 ≤ M := one_le_mul_of_one_le_of_one_le p (by linarith [Nat.cast_nonneg (α := ℝ) a])
  refine ⟨Real.sqrt (L+V),M,d,?_,q,fun k => ?_⟩
  · simpa using Real.sqrt_le_sqrt (show 1 ≤ L+V by linarith)
  let j := (a*(k+1)+1)*2
  have g : j ≤ (a+1)*2*(k+1) := by unfold j; nlinarith
  have h : 1 ≤ M*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le q (by simp)
  have z : N*j ≤ M*(k+1:ℝ) := by
    unfold M
    rw [mul_assoc N]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by linarith)
  rw [cost,← Real.sqrt_mul (by positivity),add_mul L V]
  apply Real.sqrt_le_sqrt
  refine add_le_add ((w j (by unfold j; omega)).trans
    (mul_le_mul_of_nonneg_left ?_ (by linarith))) (le_mul_of_one_le_right v (one_le_pow₀ h))
  exact (pow_le_pow_left₀ (by positivity) z _).trans
    (pow_le_pow_right₀ h (by unfold d; rw [mul_assoc]; exact Nat.mul_le_mul_left _ g))

end
end FromAxioms.PacketCost
