import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős 261(ii). A common finite test for many starting values

Every positive residual at index k has denominator 2^k. We seek a set
of future terms giving exactly that remaining sum. One step either
takes the next term or skips it. If all states at a cutoff terminate,
every earlier target has a representation.

The generic reduction below is formalized. Instantiating the test at a
large numerical cutoff requires a separate computation.
-/
namespace Erdos261Reduction

open Finset

def w (n : ℕ) : ℚ := (n:ℚ) / 2^n

def Goal (n : ℕ) : Prop := ∃ t : ℕ, 2 ≤ t ∧ ∃ a : Fin t → ℕ,
  Function.Injective a ∧ (∀ i, 1 ≤ a i) ∧
    (n:ℚ)/2^n = ∑ i, (a i : ℚ) / 2^(a i)

def CanFinish (k r : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ j ∈ s, k < j) ∧ (r:ℚ) / 2^k = ∑ j ∈ s, w j

def step (k r : ℕ) := (2*r) % (k+1)

def run (k r : ℕ) : ℕ → ℕ
  | 0 => r
  | d+1 => run (k+1) (step k r) d

theorem step_bound (k r : ℕ) : step k r ≤ k :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos k))

theorem lift_step {k r : ℕ} (hr : r ≤ k) (h : CanFinish (k+1) (step k r)) :
    CanFinish k r := by
  obtain ⟨s, hs, he⟩ := h
  unfold step at he
  by_cases htake : k+1 ≤ 2*r
  · rw [Nat.mod_eq_sub_mod htake, Nat.mod_eq_of_lt (by omega : 2*r-(k+1) < k+1)] at he
    have hout : k+1 ∉ s := fun hmem => Nat.lt_irrefl _ (hs _ hmem)
    refine ⟨insert (k+1) s, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h'|h'
      · omega
      · exact Nat.lt_trans (Nat.lt_succ_self k) (hs j h')
    · rw [sum_insert hout, ← he, w, Nat.cast_sub htake, pow_succ]
      push_cast
      field_simp
      ring
  · rw [Nat.mod_eq_of_lt (by omega : 2*r < k+1)] at he
    refine ⟨s, fun j hj => Nat.lt_trans (Nat.lt_succ_self k) (hs j hj), ?_⟩
    rw [← he, pow_succ]
    push_cast
    field_simp

theorem run_finishes {k r d : ℕ} (hr : r ≤ k) (hd : run k r d = 0) :
    CanFinish k r := by
  induction d generalizing k r with
  | zero =>
    change r = 0 at hd
    subst r
    exact ⟨∅, by simp, by simp⟩
  | succ d ih =>
    rw [run] at hd
    exact lift_step hr (ih (Nat.le_succ_of_le (step_bound k r)) hd)

theorem lift_cutoff {n N : ℕ} (hle : n ≤ N)
    (hN : ∀ r ≤ N, CanFinish N r) : ∀ r ≤ n, CanFinish n r := by
  induction hle with
  | refl => exact hN
  | step h ih =>
    apply ih
    intro r hr
    exact lift_step hr (hN _ (Nat.le_succ_of_le (step_bound _ _)))

theorem weight_lt {n j : ℕ} (hn : 2 ≤ n) (hj : n < j) : w j < w n := by
  have dec (t : ℕ) (ht : 2 ≤ t) : w (t+1) < w t := by
    unfold w
    rw [pow_succ]
    push_cast
    have he : (2:ℚ) ≤ (t:ℚ) := by exact_mod_cast ht
    field_simp
    linarith
  induction j, hj using Nat.le_induction with
  | base => exact dec n hn
  | succ j h ih => exact (dec j (by omega)).trans ih

theorem goal_of_finish {n : ℕ} (hn : 2 ≤ n) (h : CanFinish n n) : Goal n := by
  obtain ⟨s,hs,he⟩ := h
  have size : 2 ≤ s.card := by
    by_contra hsmall
    have count : s.card = 0 ∨ s.card = 1 := by omega
    rcases count with h0|h1
    · have hzero := Finset.card_eq_zero.mp h0
      subst s
      rw [sum_empty] at he
      have hpos : 0 < (n:ℚ)/2^n := by
        have : 0 < n := by omega
        positivity
      exact hpos.ne' he
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
      subst s
      rw [sum_singleton] at he
      exact (weight_lt hn (hs j (mem_singleton_self j))).ne he.symm
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, by simpa using size, fun i => (e i).val,
    fun i j hij => e.injective (Subtype.ext hij), ?_, ?_⟩
  · intro i
    exact Nat.le_trans (by omega : 1 ≤ n) (hs _ (e i).property).le
  · rw [he, ← Finset.sum_coe_sort]
    exact Fintype.sum_equiv e.symm _ _ (fun j => by simp [w])

theorem finite_test {N d : ℕ} (hn : 2 ≤ N) (test : ∀ r ≤ N, run N r d = 0) :
    ∀ n : ℕ, 0 < n → n ≤ N → Goal n := by
  have all : ∀ r ≤ N, CanFinish N r := fun r hr => run_finishes hr (test r hr)
  intro n hp hle
  by_cases one : n = 1
  · subst n
    obtain ⟨t,ht,a,hi,ha,he⟩ :=
      goal_of_finish (le_refl 2) (lift_cutoff hn all 2 (le_refl _))
    refine ⟨t,ht,a,hi,ha,?_⟩
    rw [← he]
    norm_num
  · exact goal_of_finish (by omega) (lift_cutoff hle all n (le_refl _))

#print axioms finite_test

end Erdos261Reduction
