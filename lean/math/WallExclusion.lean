import math.WallTail

/-!
# A concrete recovery loss from the three-point test

At distance s at least four choose spacing 1/s. This keeps the
penalty in the exponential within a fixed factor of the penalty
at s itself, even when s is large.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def missed (s : ℝ) := s^4/2500 * envelope (s+(1/s+1/s))

def allowance (s : ℝ) := 1-missed s^2

variable {s : ℝ}

theorem missed_pos (p : 4 ≤ s) : 0 < missed s := by
  have u : 0 < s := by linarith
  unfold missed envelope
  positivity

theorem missed_small (p : 4 ≤ s) : missed s < 1 := by
  have v : 0 < s := by linarith
  have g : s^4/2500 < exp ((s+(1/s+1/s))^2/2) := by
    have h : (1+s^2/4)^2 ≤ exp (s^2/2) := by
      have u := pow_le_pow_left₀ (by positivity) (add_one_le_exp (s^2/4)) 2
      rw [sq (exp _),← exp_add,show s^2/4+s^2/4=s^2/2 by ring,add_comm _ 1] at u
      exact u
    apply lt_of_lt_of_le _ (exp_le_exp.mpr (show s^2/2 ≤ (s+(1/s+1/s))^2/2 by
      gcongr
      exact le_add_of_nonneg_right (by positivity)))
    linarith only [h,sq_nonneg s,sq_nonneg (s^2)]
  unfold missed envelope
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  exact g

theorem allowance_range (p : 4 ≤ s) : 0 < allowance s ∧ allowance s < 1 := by
  unfold allowance
  have c := missed_pos p
  have d := missed_small p
  constructor <;> nlinarith

theorem excludes (p : 4 ≤ s) :
    4*(weight s (1/s)+1)^2*missed s < test s (1/s) (weight s (1/s)) := by
  have q : 0 < s := by linarith
  have f := test_gain p (one_div_pos.mpr q).le
  have b := (weight_small p).2
  have a := (weight_small p).1
  have c := missed_pos p
  have d : 4*(weight s (1/s)+1)^2 ≤ 16 := by nlinarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right d c.le)
  apply lt_of_lt_of_le _ f
  unfold size missed
  rw [← mul_assoc,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (exp_pos _)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (tail_bound p) (sq_nonneg (1/s)))
  field_simp
  norm_num

theorem exact_allowance (s : ℝ) :
    allowance s = 1-s^8/6250000*exp (-((s+2/s)^2)) := by
  unfold allowance missed envelope
  rw [mul_pow,sq (exp _),← exp_add,show 1/s+1/s=2/s by ring,
    show -(s+2/s)^2/2+ -(s+2/s)^2/2 = -(s+2/s)^2 by ring]
  ring

end
end Theory.WallGradient
