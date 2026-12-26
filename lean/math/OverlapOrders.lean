import Mathlib
import math.Irreducible

/-!
# Lines adapted to arbitrary distinct overlap orders

The first 2n+1 orders interlace as a₀, b₀, a₁, ..., bₙ₋₁, aₙ.
Only this finite part of a and b enters the construction.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

structure Orders (n : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  first : 0 < a 0
  last : a n < 1
  steps : ∀ i < n, a i < b i ∧ b i < a (i+1)

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

theorem increasing (h : i ≤ j) (k : j ≤ n) : R.a i ≤ R.a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    obtain ⟨u,v⟩ := R.steps j k
    exact (ih (by omega)).trans (u.trans v).le

theorem inside (h : i ≤ n) : 0 < R.a i ∧ R.a i < 1 :=
  ⟨R.first.trans_le (R.increasing (Nat.zero_le _) h), (R.increasing h le_rfl).trans_lt R.last⟩

def A : ℕ → ℝ
  | 0 => 4/(1-R.a 0)
  | i+1 => (A i + 4*R.a (i+1))/(1-R.a (i+1))

theorem pos (h : i ≤ n) : 0 < R.A i := by
  induction i with
  | zero => rw [A]; exact div_pos (by norm_num) (sub_pos.mpr (R.inside h).2)
  | succ i ih =>
    obtain ⟨u,v⟩ := R.inside h
    rw [A]
    exact div_pos (add_pos (ih (by omega)) (mul_pos (by norm_num) u)) (sub_pos.mpr v)

theorem start : R.a 0 * (R.A 0+2) < R.A 0 := by
  have k := (R.inside (Nat.zero_le n)).2
  have e : R.A 0 * (1-R.a 0) = 4 := by rw [A,div_mul_cancel₀ _ (sub_pos.mpr k).ne']
  linarith only [e,k]

def D (i : ℕ) : ℝ :=
  2 + (∑ j ∈ range (n-1), (R.A (j+1)+4)) - ∑ j ∈ range i, (R.A (j+1)+4)

theorem next (i : ℕ) : R.D i = R.D (i+1)+R.A (i+1)+4 := by
  unfold D
  rw [sum_range_succ]
  ring

theorem slope (h : i < n) : 2 ≤ R.D i := by
  have m : i ≤ n-1 := by omega
  have e : (∑ j ∈ range i, (R.A (j+1)+4)) ≤ ∑ j ∈ range (n-1), (R.A (j+1)+4) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono m)
    intro j hj _
    have := mem_range.mp hj
    exact add_nonneg (R.pos (by omega)).le (by norm_num)
  unfold D
  linarith only [e]

def line (i : ℕ) (s : ℝ) := R.A i + R.D i * s

theorem crossing (h : i < n) (s : ℝ) :
    R.line i s - R.line (i+1) s = (R.A (i+1)+4)*(s-R.a (i+1)) := by
  have z : R.A (i+1) * (1-R.a (i+1)) = R.A i + 4*R.a (i+1) := by
    rw [A,div_mul_cancel₀ _ (sub_pos.mpr (R.inside h).2).ne']
  unfold line
  rw [R.next i]
  linarith only [z]

end Orders

end
end Theory.OverlapDimension.Bands
