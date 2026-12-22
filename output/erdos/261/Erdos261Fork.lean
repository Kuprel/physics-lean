import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Erdős 261: one forking residual per step

Fix any target `x`. A prefix of a representation is a set `A` of indices at most `k`,
and its residual is `2^k * (x - ∑_{i ∈ A} i/2^i)`. Taking index `k+1` sends a residual
`R` to `2R - (k+1)`, skipping it sends `R` to `2R`, and a residual at step `k+1` can be
completed only inside `[0, k+3]`. Both choices stay strictly inside exactly when
`(k+1)/2 < R < (k+3)/2`, an open interval of length one.

Two prefixes of the same length always have residuals differing by an integer, since
`2^k * i/2^i = i * 2^(k-i)` for `i ≤ k`. Therefore all prefixes that fork at step `k`
share a single residual. For every target, at most one residual value per step can
branch. Any proof that some rational has continuum many representations, or that every
`n/2^n` has a finite one, must show that a single moving value is hit at the right
steps.
-/

namespace Erdos261Fork

open Finset

def w (n : ℕ) : ℚ := (n : ℚ) / 2 ^ n

def resid (x : ℚ) (A : Finset ℕ) (k : ℕ) : ℚ := 2 ^ k * (x - ∑ i ∈ A, w i)

theorem resid_skip (x : ℚ) (A : Finset ℕ) (k : ℕ) :
    resid x A (k + 1) = 2 * resid x A k := by
  unfold resid
  rw [pow_succ]
  ring

theorem resid_take (x : ℚ) {A : Finset ℕ} {k : ℕ} (hA : ∀ i ∈ A, i ≤ k) :
    resid x (insert (k + 1) A) (k + 1) = 2 * resid x A k - ((k : ℚ) + 1) := by
  have hn : k + 1 ∉ A := fun h => by
    have := hA _ h
    omega
  have e : (2 : ℚ) ^ (k + 1) * w (k + 1) = (k : ℚ) + 1 := by
    unfold w
    push_cast
    field_simp
  have p : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  unfold resid
  rw [sum_insert hn]
  calc (2 : ℚ) ^ (k + 1) * (x - (w (k + 1) + ∑ i ∈ A, w i))
      = 2 ^ (k + 1) * (x - ∑ i ∈ A, w i) - 2 ^ (k + 1) * w (k + 1) := by ring
    _ = 2 * (2 ^ k * (x - ∑ i ∈ A, w i)) - ((k : ℚ) + 1) := by
      rw [e, p]
      ring

/-- Both choices at step `k+1` leave a residual strictly inside `(0, k+3)` exactly on
the open fork interval. -/
theorem fork_iff (R : ℚ) (k : ℕ) :
    (0 < 2 * R - ((k : ℚ) + 1) ∧ 2 * R - ((k : ℚ) + 1) < (k : ℚ) + 3 ∧
        0 < 2 * R ∧ 2 * R < (k : ℚ) + 3) ↔
      ((k : ℚ) + 1) / 2 < R ∧ R < ((k : ℚ) + 3) / 2 := by
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  constructor
  · rintro ⟨a, -, -, d⟩
    constructor <;> linarith
  · rintro ⟨a, b⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Scaling a weight with index at most `k` by `2^k` gives an integer. -/
theorem scaled_weight {i k : ℕ} (h : i ≤ k) :
    (2 : ℚ) ^ k * w i = ((i * 2 ^ (k - i) : ℕ) : ℚ) := by
  unfold w
  have : (2 : ℚ) ^ k = 2 ^ (k - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [this]
  push_cast
  field_simp

/-- Residuals of two prefixes of the same length differ by an integer. -/
theorem resid_sub_int (x : ℚ) {A B : Finset ℕ} {k : ℕ}
    (hA : ∀ i ∈ A, i ≤ k) (hB : ∀ i ∈ B, i ≤ k) :
    ∃ m : ℤ, resid x A k - resid x B k = m := by
  refine ⟨(∑ i ∈ B, ((i * 2 ^ (k - i) : ℕ) : ℤ)) - ∑ i ∈ A, ((i * 2 ^ (k - i) : ℕ) : ℤ), ?_⟩
  have eA : (2 : ℚ) ^ k * ∑ i ∈ A, w i = ∑ i ∈ A, ((i * 2 ^ (k - i) : ℕ) : ℚ) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => scaled_weight (hA i hi)
  have eB : (2 : ℚ) ^ k * ∑ i ∈ B, w i = ∑ i ∈ B, ((i * 2 ^ (k - i) : ℕ) : ℚ) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => scaled_weight (hB i hi)
  unfold resid
  push_cast at eA eB ⊢
  linear_combination eB - eA

/-- All prefixes of length `k` that fork at step `k+1` have the same residual. -/
theorem fork_unique (x : ℚ) {A B : Finset ℕ} {k : ℕ}
    (hA : ∀ i ∈ A, i ≤ k) (hB : ∀ i ∈ B, i ≤ k)
    (fA : ((k : ℚ) + 1) / 2 < resid x A k ∧ resid x A k < ((k : ℚ) + 3) / 2)
    (fB : ((k : ℚ) + 1) / 2 < resid x B k ∧ resid x B k < ((k : ℚ) + 3) / 2) :
    resid x A k = resid x B k := by
  obtain ⟨m, hm⟩ := resid_sub_int x hA hB
  have h1 : (m : ℚ) < 1 := by linarith [fA.2, fB.1]
  have h2 : (-1 : ℚ) < m := by linarith [fA.1, fB.2]
  have a : m < 1 := by exact_mod_cast h1
  have b : -1 < m := by exact_mod_cast h2
  have m0 : m = 0 := by omega
  rw [m0, Int.cast_zero, sub_eq_zero] at hm
  exact hm

end Erdos261Fork

#print axioms Erdos261Fork.fork_unique
#print axioms Erdos261Fork.resid_take
#print axioms Erdos261Fork.fork_iff
