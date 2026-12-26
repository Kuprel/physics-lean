import Mathlib
import math.Irreducible

/-!
# A dimension test from the orders one quarter, one half and three quarters

Here a and b are fourth roots of eigenvalues. The residual is
nonnegative for arbitrary spectra and admits two useful stronger
bounds in different parts of the qubit domain.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {a b f u v : ℝ}

def cell (a b : ℝ) := a*b*(3*a-4*b)^2

theorem cell_nn (p : 0 ≤ a) (q : 0 ≤ b) : 0 ≤ cell a b :=
  mul_nonneg (mul_nonneg p q) (sq_nonneg _)

theorem cell_mid (p : 0 ≤ a) (u : a ≤ 1) (q : 1/4 ≤ b) :
    9/20*a^4-a^2*b^2 ≤ cell a b := by
  have h : 0 ≤ a*(b-a/4)*(3*a-4*b)^2 :=
    mul_nonneg (mul_nonneg p (by linarith only [u,q])) (sq_nonneg _)
  unfold cell
  linarith only [h,sq_nonneg (a*(3*a-5*b))]

theorem cell_high (p : 0 ≤ a) (u : a ≤ 1) (q : 399/400 ≤ b) (v : b ≤ 1) :
    49/50*(a^2*b^2) ≤ cell a b := by
  have i : 99/100 ≤ 4*b-3*a := by linarith only [u,q]
  have j : 49/50 ≤ (3*a-4*b)^2 := by
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) i 2
    linarith only [k]
  have m := mul_nonneg p (show 0 ≤ b by linarith only [q])
  have r : a*b ≤ 1 := mul_le_one₀ u (by linarith only [q]) v
  have d : a^2*b^2 ≤ a*b := by
    rw [← mul_pow,sq]
    exact mul_le_of_le_one_right m r
  rw [cell,mul_comm (a*b)]
  exact mul_le_mul j d (by positivity) (sq_nonneg _)

theorem low_root (p : 0 ≤ a) (u : a ≤ 1) (q : 0 ≤ b) (v : b < 1/4) :
    a^2*b^2 ≤ 1/16 := by
  have h := pow_le_pow_left₀ q v.le 2
  have i := pow_le_pow_left₀ p u 2
  linarith only [mul_le_mul i h (sq_nonneg b) (by norm_num)]

theorem opposite_root (p : 0 ≤ a) (q : 0 ≤ b) (u : a < 1/4) (v : a^4+b^4 = 1) :
    399/400 ≤ b := by
  by_contra! h
  linarith only [pow_le_pow_left₀ p u.le 4,pow_le_pow_left₀ q h.le 4,v]

theorem noise {f u v : ℝ} (h : (1-3/200)*(1/4) ≤ f)
    (p : u ≤ (1+3/200)*(1/3)) (q : v ≤ (1+3/200)*(3/16)) :
    9*u+16*v-24*f < min (9/20-f) (49/50*(f-1/16)) := by
  rw [lt_min_iff]
  constructor <;> linarith only [h,p,q]

end
end Theory.OverlapDimension
