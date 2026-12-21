import math.DropletMomentOrder

/-!
# Two weights matching the ratio of the two successive increases

The proposed support is at z and 1 with 0 < z < 1. Write x,y for
the powers of z corresponding to the gaps between the three indices.
The weight formulas are clipped for the intermediate value argument.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


open Set Filter Topology

def firstWeight (k x y : ℝ) := max (1-y-k*y*(1-x)) 0
def lastWeight (k x y : ℝ) := max (k*(1-x)-x*(1-y)) 0

def balance (X Y x v a b : ℝ) :=
  X*(v*b+a)*(b+x*a) - Y*(v*b+x*a)*(b+a)

variable {X Y k x y v a b : ℝ}

theorem weights_pos (p : 0 < k) (u : x < 1) (w : y < 1) :
    0 < firstWeight k x y + lastWeight k x y := by
  unfold firstWeight lastWeight
  have h := mul_pos (mul_pos (sub_pos.mpr u) (sub_pos.mpr w)) (add_pos zero_lt_one p)
  linarith only [h,le_max_left (1-y-k*y*(1-x)) 0,le_max_left (k*(1-x)-x*(1-y)) 0]

theorem full_weights (p : 0 < x) (q : 0 < v) (t : X < Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : 0 < a+b) (e : balance X Y x v a b = 0) :
    0 < a ∧ 0 < b := by
  unfold balance at e
  constructor
  · rcases ha.eq_or_lt with rfl|l
    · rw [zero_add] at w
      linarith only [e,mul_pos (sub_pos.mpr t) (mul_pos q (sq_pos_of_pos w))]
    exact l
  rcases hb.eq_or_lt with rfl|l
  · rw [add_zero] at w
    linarith only [e,mul_pos (sub_pos.mpr t) (mul_pos p (sq_pos_of_pos w))]
  exact l

theorem balance_neg (p : 0 < X) (u : 0 < x) (pv : 0 < v) (j : v ≤ 1) (t : X < Y*v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : 0 < a+b) : balance X Y x v a b < 0 := by
  have h : 0 < b+a := by rwa [add_comm]
  have r : 0 < b+x*a := by
    rcases ha.eq_or_lt with rfl|l
    · simpa using h
    positivity
  have ht : 0 < Y := pos_of_mul_pos_left (p.trans t) pv.le
  unfold balance
  have e := mul_nonneg (sub_nonneg.mpr j) hb
  have f := mul_nonneg (sub_nonneg.mpr j) (mul_nonneg u.le ha)
  apply sub_neg.mpr
  calc
    _ ≤ X*(b+a)*(b+x*a) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [e]) p.le) r.le
    _ < Y*v*(b+a)*(b+x*a) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right t h) r
    _ ≤ _ := by linarith only [mul_nonneg (mul_pos ht h).le f]

end
end Theory.Droplet.MomentFit
