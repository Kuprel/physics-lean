import Mathlib
import math.Irreducible

/-!
# Partial sums of a stationary array

For an even slab the off-diagonal correlations are nonnegative.
Its variance per copy increases with the number of copies. For the
odd part it decreases. The first and last variances alone control all
prefixes, even when the original detector has no parity.
-/
namespace Theory.WallPrefix
noncomputable section
set_option autoImplicit false
open Finset

def cost (G : ℕ → ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n, G i j

variable (G : ℕ → ℕ → ℝ) {N k : ℕ}

theorem increment (s : ∀ i j, G i j = G j i) (t : ∀ i j, G (i+1) (j+1) = G i j)
    (n : ℕ) : cost G (n+1) = cost G n + G 0 0 + 2*∑ i ∈ range n, G 0 (i+1) := by
  unfold cost
  rw [sum_range_succ']
  simp_rw [sum_range_succ',t,fun i => s (i+1) 0,sum_add_distrib]
  ring

theorem convex (s : ∀ i j, G i j = G j i) (t : ∀ i j, G (i+1) (j+1) = G i j)
    (p : ∀ i, i+1 < N → 0 ≤ G 0 (i+1)) (b : k ≤ N) :
    (N:ℝ)*cost G k ≤ k*cost G N := by
  have low (m : ℕ) (a : m < N) :
      cost G m ≤ m*(cost G (m+1)-cost G m) := by
    induction m with
    | zero => simp [cost]
    | succ m ih =>
      have u : cost G (m+1) - cost G m ≤ cost G (m+1+1)-cost G (m+1) := by
        rw [increment G s t (m+1),increment G s t m,sum_range_succ]
        linarith only [p m a]
      rw [Nat.cast_succ]
      linarith only [ih (by omega),mul_le_mul_of_nonneg_left u
        (show (0:ℝ) ≤ m+1 by positivity)]
  induction N with
  | zero => simp [show k = 0 by omega]
  | succ N ih =>
    rcases b.eq_or_lt with rfl|lt
    · exact le_rfl
    by_cases e : N = 0
    · simp [show k = 0 by omega,cost]
    have h := ih (fun i r => p i (by omega)) (by omega) (fun i r => low i (by omega))
    have v := low N (by omega)
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast Nat.pos_of_ne_zero e)
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ N+1 by positivity),
      mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) k)]

theorem concave (s : ∀ i j, G i j = G j i) (t : ∀ i j, G (i+1) (j+1) = G i j)
    (p : ∀ i, i+1 < N → G 0 (i+1) ≤ 0) (b : k ≤ N) :
    cost G k ≤ k*G 0 0 := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have z := sum_nonpos (s := range k) (f := fun i => G 0 (i+1))
      (fun i j => p i (by have := mem_range.mp j; omega))
    rw [increment G s t k,Nat.cast_succ]
    linarith only [ih (by omega),z]

theorem control {E O S : ℕ → ℝ} (n : 0 < N)
    (split : ∀ i, S i = E i + O i) (ep : 0 ≤ E 1) (op : 0 ≤ O N)
    (left : (N:ℝ)*E k ≤ k*E N) (right : O k ≤ k*O 1) :
    S k ≤ k*(S 1 + S N/N) := by
  have a : 0 < (N:ℝ) := by exact_mod_cast n
  rw [split,split 1,split N]
  field_simp
  linarith only [left,mul_le_mul_of_nonneg_left right a.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) op,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) a.le) ep]

end
end Theory.WallPrefix
