import Mathlib
import math.Irreducible

/-!
# A consequence of all adjacent log-convexity tests for positive data
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {M : ℕ → ℝ} {m a b i j : ℕ}

def Adjacent (M : ℕ → ℝ) := ∀ n, M (n+1)^2 ≤ M n * M (n+2)

def pairedLog (M : ℕ → ℝ) (m i : ℕ) :=
  log (M (m-i)) + log (M (m+i)) - 2*log (M m)

def halfSpread (M : ℕ → ℝ) (m i : ℕ) :=
  √(M (m-i)*M (m+i))/M m

theorem increments (p : ∀ i, 0 < M i) (q : Adjacent M) :
    Monotone (fun i => log (M (i+1))-log (M i)) := by
  apply monotone_nat_of_le_succ
  intro i
  have t := Real.log_le_log (sq_pos_of_pos (p _)) (q i)
  rw [log_pow,log_mul (p _).ne' (p _).ne'] at t
  push_cast at t
  linarith only [t]

theorem pair_step (M : ℕ → ℝ) (h : i < m) :
    pairedLog M m (i+1) - pairedLog M m i =
      (log (M (m+i+1)) - log (M (m+i))) -
      (log (M (m-(i+1)+1)) - log (M (m-(i+1)))) := by
  rw [show m-(i+1)+1 = m-i by omega]
  unfold pairedLog
  rw [← add_assoc m i 1]
  ring

theorem pair_step_order (p : ∀ i, 0 < M i) (q : Adjacent M) (u : i ≤ j) (v : j < m) :
    pairedLog M m (i+1) - pairedLog M m i ≤ pairedLog M m (j+1) - pairedLog M m j := by
  rw [pair_step M (u.trans_lt v),pair_step M v]
  exact sub_le_sub (increments p q (show m+i ≤ m+j by omega))
    (increments p q (show m-(j+1) ≤ m-(i+1) by omega))

theorem pair_start (M : ℕ → ℝ) (m : ℕ) : pairedLog M m 0 = 0 := by
  simp only [pairedLog,Nat.sub_zero,add_zero]
  ring

theorem pair_nn (p : ∀ i, 0 < M i) (q : Adjacent M) (u : i ≤ m) :
    0 ≤ pairedLog M m i := by
  induction i with
  | zero => exact (pair_start M m).ge
  | succ i ih =>
    have k := increments p q (show m-(i+1) ≤ m+i by omega)
    have z := pair_step M (show i < m from u)
    exact (ih (by omega)).trans (sub_nonneg.mp ((sub_nonneg.mpr k).trans z.ge))

theorem pair_tangent (p : ∀ i, 0 < M i) (q : Adjacent M) (u : a < m) (v : b ≤ m) :
    pairedLog M m a + ((b:ℝ)-a) * (pairedLog M m (a+1)-pairedLog M m a) ≤ pairedLog M m b := by
  rcases le_total a b with h|h
  · induction b, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      push_cast
      linarith only [ih (by omega),pair_step_order p q hj v]
  have w (j : ℕ) (k : j ≤ a) :
      pairedLog M m a + ((j:ℝ)-a) * (pairedLog M m (a+1)-pairedLog M m a) ≤ pairedLog M m j := by
    induction k using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      push_cast at ih
      linarith only [ih,pair_step_order p q (show j ≤ a by omega) u]
  exact w b h

theorem pair_average (p : ∀ i, 0 < M i) (q : Adjacent M) (u : a < b) (v : b ≤ m) :
    (b:ℝ)*pairedLog M m a ≤ (a:ℝ)*pairedLog M m b := by
  have i := pair_tangent p q (u.trans_le v) (Nat.zero_le _)
  rw [pair_start,Nat.cast_zero] at i
  have j := pair_tangent p q (u.trans_le v) v
  have k : (a:ℝ) ≤ b := by exact_mod_cast u.le
  linarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) a)]

end
end Theory.SymmetricMoments
