import math.DropletFourRatios

/-!
# Uniform bounds for the gain-independent ratios from rank eight

At rank seven the two ratios reduce to rationals. In all subsequent
ranks the change of variable N = x + 8 gives strict sign certificates.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


theorem first_ratios : outer 7 = 202/3217 ∧ innerRatio 7 = 576/16085 := by
  norm_num [outer,innerRatio,column,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 3200000 in
theorem outer_polynomial (x : ℝ) (p : 0 ≤ x) :
    poly (x+1) 6 * poly (x+1) 0 < 11*(poly (x+1) 4 * poly (x+1) 2) := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg p 2, pow_nonneg p 3, pow_nonneg p 4, pow_nonneg p 5, pow_nonneg p 6, pow_nonneg p 7, pow_nonneg p 8, pow_nonneg p 9, pow_nonneg p 10, pow_nonneg p 11, pow_nonneg p 12, pow_nonneg p 13, pow_nonneg p 14]

set_option maxHeartbeats 3200000 in
theorem inner_polynomial (x : ℝ) (p : 0 ≤ x) :
    8*(poly (x+1) 3)^2 < 5*(poly (x+1) 4 * poly (x+1) 2) := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg p 2, pow_nonneg p 3, pow_nonneg p 4, pow_nonneg p 5, pow_nonneg p 6, pow_nonneg p 7, pow_nonneg p 8, pow_nonneg p 9, pow_nonneg p 10, pow_nonneg p 11, pow_nonneg p 12, pow_nonneg p 13, pow_nonneg p 14]

theorem rank_ratio_bounds {N : ℕ} (hn : 8 ≤ N) :
    1/11 < outer N ∧ 8*innerRatio N < 5*outer N := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  have e (i j : ℕ) (s : i+j = 6) :
      (m+7:ℝ)^6 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [show (m+7:ℝ)^6 = (m+7:ℝ)^i*(m+7:ℝ)^j by rw [← pow_add,s],sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i (by omega),polynomial m j (by omega)]
    ring
  have q : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))
  have a := outer_polynomial _ q
  have b := inner_polynomial _ q
  rw [sub_add_cancel] at a b
  have z : 0 < column (m+7) 6 * column (m+7) 0 :=
    mul_pos (positive (by omega) (by decide)) (positive (by omega) (by decide))
  have u := mul_lt_mul_of_pos_left a (by positivity : 0 < (m.factorial:ℝ)^2)
  have v := mul_lt_mul_of_pos_left b (by positivity : 0 < (m.factorial:ℝ)^2)
  have h : 0 < (m+7:ℝ)^6 := by positivity
  unfold outer innerRatio
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) z,one_mul,mul_comm _ 11,
      ← mul_lt_mul_iff_right₀ h,mul_left_comm _ 11,e 6 0 rfl,e 4 2 rfl]
    linarith only [u]
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right z,
    ← mul_lt_mul_iff_right₀ h,mul_left_comm _ 8,mul_left_comm _ 5,sq (column _ _),
    e 3 3 rfl,e 4 2 rfl]
  linarith only [v]

end
end Theory.Droplet.MomentFit
