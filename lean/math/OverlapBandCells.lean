import Mathlib
import math.Irreducible

/-!
# Localizing eigenvalues using three power sums

The scale X in the tangent inequality is free. A small column is
controlled by this tangent at order a. A large column is controlled
by the higher reading c. Only the interior case 0 < a < b < c < 1
requires no support conventions.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {a b c θ p q t H X : ℝ}

def sample (s p q : ℝ) := p^(1-s) * q^s

theorem sample_nn (s : ℝ) (u : 0 ≤ p) (v : 0 ≤ q) : 0 ≤ sample s p q :=
  mul_nonneg (Real.rpow_nonneg u _) (Real.rpow_nonneg v _)

theorem ratio (s : ℝ) (u : 0 ≤ p) (v : 0 < q) :
    sample s p q = q*(p/q)^(1-s) := by
  rw [sample,Real.div_rpow u v.le,← mul_div_assoc,eq_div_iff (Real.rpow_pos_of_pos v _).ne',
    mul_assoc,← Real.rpow_add v,show s+(1-s) = 1 by ring, Real.rpow_one,mul_comm]

theorem tangent (m : a < b) (n : b < 1) (x : 0 < X) (r : 0 ≤ p)
    (e : θ = (1-b)/(1-a)) :
    p^(1-b) ≤ θ*X^(a-b)*p^(1-a)+(1-θ)*X^(1-b) := by
  have j : 0 < 1-a := sub_pos.mpr (m.trans n)
  have l : 0 ≤ θ := by rw [e]; exact (div_pos (sub_pos.mpr n) j).le
  have k : θ ≤ 1 := by rw [e]; exact (div_le_one j).mpr (by linarith)
  have h := Real.geom_mean_le_arith_mean2_weighted l (sub_nonneg.mpr k)
    (Real.rpow_nonneg (div_nonneg r x.le) (1-a)) (zero_le_one' ℝ) (by ring)
  rw [← Real.rpow_mul (div_nonneg r x.le),show (1-a)*θ = 1-b by
    rw [mul_comm]; exact (eq_div_iff j.ne').mp e, Real.one_rpow,mul_one,mul_one] at h
  have ident (s : ℝ) : X^(1-b)*(p/X)^(1-s) = X^(s-b)*p^(1-s) := by
    rw [Real.div_rpow r x.le,← mul_div_assoc,div_eq_iff (Real.rpow_pos_of_pos x _).ne',
      mul_right_comm (X^(s-b)),← Real.rpow_add x,show s-b+(1-s) = 1-b by ring]
  have z := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg x.le (1-b))
  rw [ident b,sub_self,Real.rpow_zero,one_mul,mul_add,mul_left_comm _ θ,
    ident a,← mul_assoc,mul_comm _ (1-θ)] at z
  exact z

theorem low (m : a < b) (n : b < 1) (s : b ≠ 0) (x : 0 < X)
    (u : 0 ≤ p) (v : 0 ≤ q) (w : q ≤ t) (e : θ = (1-b)/(1-a)) :
    sample b p q ≤ θ*X^(a-b)*sample a p q + (1-θ)*X^(1-b)*t := by
  have j : 0 < 1-a := sub_pos.mpr (m.trans n)
  have l : 0 ≤ θ := by rw [e]; exact (div_pos (sub_pos.mpr n) j).le
  have k : 0 ≤ 1-θ := sub_nonneg.mpr (by rw [e]; exact (div_le_one j).mpr (by linarith))
  rcases v.eq_or_lt with z|z
  · subst q
    have f := sample_nn a u (le_refl (0:ℝ))
    rw [sample,Real.zero_rpow s,mul_zero]
    positivity
  have h := mul_le_mul_of_nonneg_left (tangent m n x (div_nonneg u v) e) v
  rw [ratio b u z,ratio a u z]
  refine h.trans ?_
  rw [mul_add,mul_left_comm q,mul_comm q ((1-θ)*X^(1-b))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left w (by positivity))

theorem high (m : b < c) (n : c ≤ 1) (h : 0 < H)
    (u : 0 ≤ p) (w : p ≤ 1) (v : H ≤ q) :
    sample b p q ≤ (1/H)^(c-b)*sample c p q := by
  have z := h.trans_le v
  have j := Real.rpow_le_rpow (div_nonneg u z.le) (div_le_div₀ zero_le_one w h v) (sub_nonneg.mpr m.le)
  rw [ratio b u z,ratio c u z,show 1-b = c-b+(1-c) by ring,
    Real.rpow_add_of_nonneg (div_nonneg u z.le) (sub_nonneg.mpr m.le) (sub_nonneg.mpr n),
    mul_left_comm ((1/H)^(c-b))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j (by positivity)) z.le

end
end Theory.OverlapDimension.Bands
