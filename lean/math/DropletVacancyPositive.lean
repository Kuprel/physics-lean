import math.DropletVacancySeries
import Mathlib.Tactic.Linarith

/-!
# Positivity after eliminating translation from a vacancy

The absolute values in the inverse transform decrease. Once
the charge exceeds one the first decrease is strict. The
charge-one state has zero norm and disappears from the space.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

def term (N k r : ℕ) := ((N-k+r).factorial:ℝ) / ((N:ℝ)^r * r.factorial)

theorem alternating (f : ℕ → ℝ) (n : ℕ) (p : ∀ j, 0 ≤ f j)
    (d : ∀ j < n, f (j+1) ≤ f j) :
    f 0 - f 1 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * f j ∧
    ∑ j ∈ range (n+1), (-1:ℝ)^j * f j ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using p 1
  | succ n ih =>
    have a := ih (fun j => f (j+1)) (fun _ => p _) (fun j h => d (j+1) (by omega))
    have b : 0 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * f (j+1) := by
      rcases n with _|n
      · simpa using p 1
      exact le_trans (sub_nonneg.mpr (d 1 (by omega))) a.1
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    exact ⟨by linarith [a.2],by linarith⟩

variable {N k r : ℕ}

theorem formula (h : k ≤ N) :
    weight N k = ∑ r ∈ range (k+1), (-1:ℝ)^r * term N k r := by
  rw [weight,shift]
  apply sum_congr rfl
  intro r b
  have a := mem_range_succ_iff.mp b
  rw [raw,ite_eq_left (by omega),show N-(k-r) = N-k+r by omega,term,neg_pow,inv_pow]
  ring

theorem decreasing (h : k ≤ N) (d : r < k) : term N k (r+1) ≤ term N k r := by
  have n : 0 < N := by omega
  have b : ((N-k+r+1:ℕ):ℝ) ≤ (N:ℝ) * ((r:ℝ)+1) := by
    exact_mod_cast (show N-k+r+1 ≤ N*(r+1) from le_trans (by omega : N-k+r+1 ≤ N)
      (Nat.le_mul_of_pos_right _ (by omega)))
  rw [term,term,← Nat.add_assoc,Nat.factorial_succ,Nat.factorial_succ r,pow_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ r]
  field_simp
  exact b

theorem weight_zero (N : ℕ) : weight N 0 = (N.factorial:ℝ) := by
  simp [formula (Nat.zero_le N),term]

theorem weight_one (h : 0 < N) : weight N 1 = 0 := by
  rw [formula h]
  simp [sum_range_succ,term,Nat.sub_add_cancel h]
  rw [show N.factorial = N*(N-1).factorial by
    cases N with
    | zero => omega
    | succ j => simp [Nat.factorial_succ]]
  push_cast
  field_simp
  ring

theorem weight_positive (h : k ≤ N) (d : k ≠ 1) : 0 < weight N k := by
  rcases k.eq_zero_or_pos with z|v
  · rw [z,weight_zero]; positivity
  have n : 0 < N := by omega
  have b : term N k 1 < term N k 0 := by
    simp [term,Nat.factorial_succ]
    field_simp
    exact_mod_cast (show N-k+1 < N by omega)
  rw [formula h]
  exact lt_of_lt_of_le (sub_pos.mpr b)
    (alternating (term N k) k (fun _ => by unfold term; positivity) (fun _ => decreasing h)).1

theorem weight_nonneg (h : k ≤ N) : 0 ≤ weight N k := by
  by_cases d : k = 1
  · subst k; rw [weight_one h]
  exact (weight_positive h d).le

end
end Theory.Droplet.Vacancy
