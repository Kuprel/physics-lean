import math.OverlapOrders

/-!
# The lower envelope and the disjoint eigenvalue intervals
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

theorem right_of (h : i ≤ j) (k : j ≤ n) (w : s ≤ R.a (i+1)) :
    R.line i s ≤ R.line j s := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply (ih (by omega)).trans
    apply sub_nonpos.mp
    rw [R.crossing k s]
    exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg (R.pos k).le (by norm_num))
      (sub_nonpos.mpr (w.trans (R.increasing (Nat.succ_le_succ hj) k)))

theorem left_of (h : i ≤ j) (k : j ≤ n) (w : R.a j ≤ s) :
    R.line j s ≤ R.line i s := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have z := ih (by omega) ((R.increasing (Nat.le_succ j) k).trans w)
    apply le_trans _ z
    apply sub_nonneg.mp
    rw [R.crossing k s]
    exact mul_nonneg (add_nonneg (R.pos k).le (by norm_num)) (sub_nonneg.mpr w)

theorem minimum (h : i < n) (k : j < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1)) :
    R.line i s ≤ R.line j s := by
  rcases le_total i j with m|m
  · exact R.right_of m k.le r
  exact R.left_of m h.le l

theorem separate (h : i < j) (k : j ≤ n) : R.D j + R.A j + 2 < R.D i - 1 := by
  induction j, h using Nat.le_induction with
  | base => rw [R.next i]; linarith
  | succ j hj ih =>
    have o := ih (by omega)
    have p := R.pos (i := j) (by omega)
    rw [R.next j] at o
    linarith only [o,p]

def lowEnd (i : ℕ) (T : ℝ) := exp (-(R.A i+R.D i+2)*T)
def highEnd (i : ℕ) (T : ℝ) := exp (-(R.D i-1)*T)

theorem ordered (h : i < j) (k : j ≤ n) (p : 0 < T) :
    R.highEnd i T ≤ R.lowEnd j T := by
  rw [highEnd,lowEnd,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith only [R.separate h k])) p.le

theorem high_le (h : i < n) (p : 0 < T) : R.highEnd i T ≤ exp (-T) := by
  rw [highEnd,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right (R.slope h) p.le]

theorem low_le (h : i < n) (p : 0 < T) : R.lowEnd i T ≤ R.highEnd i T := by
  rw [lowEnd,highEnd,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith only [R.pos h.le]) p.le

theorem first_le (h : i < n) (p : 0 < T) : R.lowEnd 0 T ≤ R.lowEnd i T := by
  rcases (Nat.zero_le i).eq_or_lt with z|z
  · rw [z]
  exact (R.low_le (z.trans h) p).trans (R.ordered z h.le p)

end Orders

end
end Theory.OverlapDimension.Bands
