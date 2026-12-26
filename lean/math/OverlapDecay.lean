import Mathlib
import math.Irreducible

/-!
# Comparing exponential scales including all sufficiently large parameters
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

variable {x y u v : ℝ}

def decay (x T : ℝ) := exp (-x*T)

theorem vanish (p : 0 < x) : Tendsto (decay x) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p))

theorem smaller (u : ℝ) (h : x < y) (p : 0 < v) :
    ∀ᶠ T in atTop, u*decay y T < v*decay x T := by
  have t := (vanish (sub_pos.mpr h)).const_mul u
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds p)] with T k
  have i := mul_lt_mul_of_pos_right k (exp_pos (-x*T))
  rwa [mul_assoc,decay,← exp_add,show -(y-x)*T+-x*T = -y*T by ring] at i

theorem power_exp (x T s : ℝ) : decay x T ^ s = decay (x*s) T := by
  rw [decay,decay,← Real.exp_mul]
  congr 1
  ring

theorem increasing_scale {T : ℝ} (p : 0 < T) (h : x ≤ y) : decay y T ≤ decay x T :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) p.le)

theorem mul_decay (a b x y T : ℝ) :
    a * decay x T * (b * decay y T) = a*b * decay (x+y) T := by
  rw [decay,decay,decay,show -(x+y)*T = -x*T+-y*T by ring,Real.exp_add]
  ring

end
end Theory.OverlapDimension.Bands
