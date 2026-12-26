import Mathlib
import math.Irreducible

/-!
# A logarithmic coordinate on a finite null interval

The affine coordinate is x. Both v and x range over the unit interval.
R sets the range in boost time. A null energy density transforms with
two inverse Jacobians and the area integral absorbs one of them.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def span (R : ℝ) := 1 - exp (-R)
def x (R v : ℝ) := (1 - exp (-R*v)) / span R
def J (R v : ℝ) := R * exp (-R*v) / span R
def chart (R s : ℝ) := -log (1-span R*s) / R

variable {R s v : ℝ}

theorem span_pos (h : 0 < R) : 0 < span R :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

theorem positive (h : 0 < R) (v : ℝ) : 0 < J R v :=
  div_pos (mul_pos h (exp_pos _)) (span_pos h)

theorem ends (h : 0 < R) : x R 0 = 0 ∧ x R 1 = 1 := by
  exact ⟨by simp [x],by rw [x,mul_one]; exact div_self (span_pos h).ne'⟩

theorem x_rate (R v : ℝ) : HasDerivAt (x R) (J R v) v := by
  apply (((((hasDerivAt_id' v).const_mul (-R)).exp).const_sub 1).div_const (span R)).congr_deriv
  rw [J]
  ring

theorem chart_x (h : 0 < R) (v : ℝ) : chart R (x R v) = v := by
  rw [chart,x,mul_div_cancel₀ _ (span_pos h).ne',sub_sub_cancel,log_exp]
  field_simp

theorem chart_arg (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    exp (-R) ≤ 1-span R*s ∧ 1-span R*s ≤ 1 := by
  have ha := mul_le_of_le_one_right (span_pos h).le hs.2
  have hb := mul_nonneg (span_pos h).le hs.1
  unfold span at *
  constructor <;> linarith

theorem chart_maps (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    chart R s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := chart_arg h hs
  have hp := (exp_pos _).trans_le ha
  rw [chart]
  exact ⟨div_nonneg (neg_nonneg.mpr (log_nonpos hp.le hb)) h.le,
    (div_le_one h).mpr (by linarith [log_le_log (exp_pos _) ha,log_exp (-R)])⟩

theorem x_chart (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) : x R (chart R s) = s := by
  have hp := (exp_pos _).trans_le (chart_arg h hs).1
  rw [x,chart,neg_mul, mul_div_cancel₀ _ h.ne',neg_neg,exp_log hp,sub_sub_cancel,
    mul_div_cancel_left₀ _ (span_pos h).ne']

theorem chart_rate (h : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (chart R) (J R (chart R s))⁻¹ s := by
  have hp := (exp_pos _).trans_le (chart_arg h hs).1
  apply (((((hasDerivAt_id' s).const_mul (span R)).const_sub 1).log hp.ne').neg.div_const R).congr_deriv
  rw [J,chart,neg_mul,mul_div_cancel₀ _ h.ne',neg_neg,exp_log hp,inv_div,div_eq_mul_inv (span R),mul_inv_rev]
  ring

theorem weight (h : 0 < R) (v : ℝ) :
    (1-x R v) / J R v ≤ 1/R := by
  have ha := span_pos h
  rw [div_le_div_iff₀ (positive h v) h,x,J]
  field_simp
  unfold span
  nlinarith [mul_pos h (exp_pos (-R))]


end
end Theory.LocalReset
