import math.SlabProfile

/-!
# An explicit order that violates the moment bound

The order is allowed to be very large. It depends only on the
dimensionless scaled displacement. No lattice, period or numerical
evaluation enters this estimate.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Real

def start := 2000 + 1600*exp 1
def order (z : ℝ) := ⌈exp (13*z)⌉₊

theorem start_floor : 2000 ≤ start := le_add_of_nonneg_right (by positivity)

variable {z : ℝ}

theorem order_cap (p : start ≤ z) : ((2*order z:ℕ):ℝ)*exp (-16*z) ≤ 1 := by
  have h := start_floor.trans p
  have r : 1 ≤ exp (13*z) := one_le_exp_iff.mpr (by linarith)
  have a : ((2*order z:ℕ):ℝ) ≤ 4*exp (13*z) := by
    unfold order
    push_cast
    linarith only [Nat.ceil_lt_add_one (exp_pos (13*z)).le,r]
  have b : 4 ≤ exp (3*z) := by linarith only [add_one_le_exp (3*z),h]
  apply (mul_le_mul_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_right b (exp_pos _).le))
    (exp_pos _).le).trans_eq
  rw [← exp_add,← exp_add,show 3*z+13*z+ -16*z=0 by ring,exp_zero]

theorem second_large (p : start ≤ z) :
    exp (z/2) ≤ -((2*order z:ℕ):ℝ)*profile z 1 := by
  have m : exp (13*z) ≤ (order z:ℝ) := Nat.le_ceil _
  have a := prominent (start_floor.trans p)
  have v := mul_le_mul_of_nonneg_right m (exp_pos (-(25/2)*z)).le
  rw [← exp_add,show 13*z+ -(25/2)*z=z/2 by ring] at v
  push_cast
  linarith only [v,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (order z))]

theorem violation (p : start ≤ z) : 100*z < diff (2*order z) (profile z) 0 := by
  have h := start_floor.trans p
  have b : 0 ≤ z := by linarith
  have e := first_terms (by norm_num : (0:ℝ) ≤ 1600) (exp_pos _).le (order_cap p)
    (profile_tail b)
  have a : -1600 ≤ profile z 0 := by
    have v := (abs_le.mp (small_profile b 0 (d:=0) (by norm_num))).1
    simpa using v
  have c : (z/4+1)^2 ≤ exp (z/2) := by
    have q := pow_le_pow_left₀ (by positivity) (add_one_le_exp (z/4)) 2
    rwa [sq (exp _),← exp_add,show z/4+z/4=z/2 by ring] at q
  have d := second_large p
  unfold start at p
  linarith only [a,b,h,p,c,d,(abs_le.mp e).1,
    mul_nonneg (sub_nonneg.mpr h) b]

end
end Theory.SlabDifference
