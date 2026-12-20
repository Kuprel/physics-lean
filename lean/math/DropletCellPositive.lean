import math.DropletCellOrdering

/-!
# Signs of the centered vacuum powers

The difference of two Gaussian orderings controls every term
away from the last one. At the last term the constant moment is
essential to the sign. This also gives a direct consistency test
for the proposed norm prescription at every order.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Finset

def part (N q r : ℕ) :=
  (q.choose r:ℝ)^2 * r.factorial *
    ((1-(N:ℝ)⁻¹)^r - (-(N:ℝ)⁻¹)^r) * lowerTrace N (q-r)

def endPart (N q : ℕ) :=
  (q.factorial:ℝ) * N * ((1-(N:ℝ)⁻¹)^q + ((N:ℝ)-1) * (-(N:ℝ)⁻¹)^q)

theorem lower_zero (N : ℕ) : lowerTrace N 0 = N := by simp [lowerTrace]

theorem split (N q : ℕ) :
    centered N q = (∑ r ∈ range q, part N q r) + endPart N q := by
  rw [center_formula,shift_choose,shift_choose,sum_range_succ,sum_range_succ,
    add_sub_add_comm,add_assoc,← sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro r _
    rw [part]
    ring
  · rw [Nat.choose_self,Nat.sub_self,lower_zero,endPart]
    push_cast
    ring

variable {N q : ℕ}

theorem part_nonneg (h : 2 ≤ N) (q r : ℕ) : 0 ≤ part N q r := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h
  have p : 0 < (N:ℝ) := by linarith
  have a : (N:ℝ)⁻¹ ≤ 1-(N:ℝ)⁻¹ := by field_simp; linarith
  have d : (-(N:ℝ)⁻¹)^r ≤ (1-(N:ℝ)⁻¹)^r := by
    apply le_trans (le_abs_self _)
    rw [abs_pow,abs_neg,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) a _
  have u := sub_nonneg.mpr d
  have t : 0 ≤ lowerTrace N (q-r) := sum_nonneg fun _ _ => by positivity
  unfold part
  positivity

theorem end_lower (h : 2 ≤ N) (q : ℕ) :
    (q.factorial:ℝ) * N * ((((N:ℝ)-1)^q - ((N:ℝ)-1)) * (N:ℝ)⁻¹^q) ≤
    endPart N q := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h
  have p : 0 < (N:ℝ) := by linarith
  have u := neg_abs_le ((-(N:ℝ)⁻¹)^q)
  rw [abs_pow,abs_neg,abs_of_nonneg (by positivity)] at u
  rw [endPart,show 1-(N:ℝ)⁻¹ = ((N:ℝ)-1)*(N:ℝ)⁻¹ by field_simp,
    mul_pow,sub_mul,sub_eq_add_neg,← mul_neg]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ (N:ℝ)-1)) _)
    (by positivity)

theorem terms_nonneg (h : 2 ≤ N) (q : ℕ) : 0 ≤ ∑ r ∈ range q, part N q r :=
  sum_nonneg fun r _ => part_nonneg h q r

theorem nonnegative (h : 2 ≤ N) (q : ℕ) : 0 ≤ centered N q := by
  rw [split]
  refine add_nonneg (terms_nonneg h q) ?_
  rcases q.eq_zero_or_pos with e|p
  · rw [e,endPart,pow_zero,pow_zero,mul_one,add_sub_cancel]
    positivity
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h
  have a : (N:ℝ)-1 ≤ ((N:ℝ)-1)^q := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ (N:ℝ)-1) p
  have t := sub_nonneg.mpr a
  exact le_trans (by positivity) (end_lower h q)

theorem positive (d : 2 ≤ q) (h : q ≤ N) : 0 < centered N q := by
  rw [split]
  refine add_pos_of_nonneg_of_pos (terms_nonneg (d.trans h) _) ?_
  by_cases n : N = 2
  · have e : q = 2 := by omega
    norm_num [n,e,endPart,Nat.factorial]
  have hn : (2:ℝ) < N := by exact_mod_cast (show 2 < N by omega)
  have a : (N:ℝ)-1 < ((N:ℝ)-1)^q := by
    simpa only [pow_one] using pow_lt_pow_right₀ (by linarith : 1 < (N:ℝ)-1)
      (show 1 < q by omega)
  have t := sub_pos.mpr a
  have p : 0 < (N:ℝ) := by linarith
  exact lt_of_lt_of_le (by positivity) (end_lower (d.trans h) q)

end
end Theory.Droplet.Cell
