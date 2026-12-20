import math.EventFlashSignal

/-!
# Numerical windows for the transition probabilities

The output uses the same comparison and the same calibration for
both directions. All bounds are rational.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Set

variable {v t : ℝ}

theorem signal_strict (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603) :
    StrictMonoOn (signal v) (Icc 0 33.03) := by
  have r := sqrt_pos.mpr (show 0 < v by linarith only [p])
  have b : √v ≤ 0.0454 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [q]⟩
  intro x h y k lt
  have w : 0 < π/2-√v*y := by
    linarith only [mul_le_mul b k.2 k.1 (by norm_num),pi_gt_d4]
  have m : π/2-√v*x ≤ π/2 := sub_le_self _ (mul_nonneg r.le h.1)
  have j := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ π/2-√v*y by linarith only [w,pi_pos]) m
    (sub_lt_sub_left (mul_lt_mul_of_pos_left lt r) _)
  have z := pow_lt_pow_left₀ j (sin_pos_of_pos_of_lt_pi w
    (by linarith only [mul_nonneg r.le k.1,pi_pos])).le (show 2 ≠ 0 by decide)
  rw [signal,signal,exp_lt_exp,neg_lt_neg_iff,mul_lt_mul_iff_right₀ pi_pos,
    add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_left z (by linarith only [q])

theorem with_early (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603) (z : 30.84 < t ∧ t < 33.03) :
    0.905 < signal v t ∧ signal v t < 0.978 := by
  apply signal_bounds (l:=0.0711) (h:=0.1729) (a:=0.02227) (b:=0.0993) p q z.1 z.2
  all_goals norm_num [costLow,costHigh]

theorem against_early (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603) (z : 20.97 < t ∧ t < 22.37) :
    0.341 < signal v t ∧ signal v t < 0.420 := by
  apply signal_bounds (l:=0.5551) (h:=0.6203) (a:=0.8757) (b:=1.066) p q z.1 z.2
  all_goals norm_num [costLow,costHigh]

theorem with_late (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603) (z : 32.54 < t ∧ t < 33.03) :
    0.965 < signal v t ∧ signal v t < 0.978 := by
  apply signal_bounds (l:=0.0711) (h:=0.0958) (a:=0.02227) (b:=0.0352) p q z.1 z.2
  all_goals norm_num [costLow,costHigh]

theorem against_late (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603) (z : 22.09 < t ∧ t < 22.37) :
    0.396 < signal v t ∧ signal v t < 0.420 := by
  apply signal_bounds (l:=0.5551) (h:=0.5695) (a:=0.8757) (b:=0.9181) p q z.1 z.2
  all_goals norm_num [costLow,costHigh]

end
end Theory.EventGeometry.Spherical.Normal
