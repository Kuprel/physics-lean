import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Removing the independent translation oscillator

Use the generating series of squared moments with two factorials.
Adding one complex Gaussian coordinate of variance t convolves
the coefficients with exp(tX). The inverse is exp(-tX). This
identity is formal at every degree and needs no convergence input.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def series (w : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j => w j / (j.factorial:ℝ)^2)

def shift (t : ℝ) (w : ℕ → ℝ) (q : ℕ) :=
  ∑ r ∈ range (q+1), t^r / r.factorial * (q.descFactorial r:ℝ)^2 * w (q-r)

theorem series_coeff (w : ℕ → ℝ) (j : ℕ) :
    coeff j (series w) = w j / (j.factorial:ℝ)^2 := coeff_mk _ _

theorem series_injective : Function.Injective series := by
  intro w v e
  funext j
  have d := congrArg (coeff j) e
  rw [series_coeff,series_coeff] at d
  exact (div_left_inj₀ (by positivity : (j.factorial:ℝ)^2 ≠ 0)).mp d

theorem series_shift (t : ℝ) (w : ℕ → ℝ) :
    series (shift t w) = rescale t (exp ℝ) * series w := by
  ext q
  rw [series_coeff,shift,sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r hr
  rw [coeff_rescale,coeff_exp,series_coeff,map_div₀,map_one,map_natCast]
  rw [← Nat.factorial_mul_descFactorial (mem_range_succ_iff.mp hr),Nat.cast_mul]
  have c : 0 < (q.descFactorial r:ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (mem_range_succ_iff.mp hr)
  field_simp

theorem compose (t u : ℝ) (w : ℕ → ℝ) :
    shift t (shift u w) = shift (t+u) w := by
  apply series_injective
  rw [series_shift,series_shift,series_shift,← mul_assoc,exp_mul_exp_eq_exp_add]

theorem unchanged (w : ℕ → ℝ) : shift 0 w = w := by
  apply series_injective
  rw [series_shift,rescale_zero,RingHom.comp_apply,constantCoeff_exp,map_one,one_mul]

theorem inverse (t : ℝ) (w : ℕ → ℝ) : shift (-t) (shift t w) = w := by
  rw [compose,neg_add_cancel,unchanged]

theorem recover {t : ℝ} {v w : ℕ → ℝ} :
    shift t v = w ↔ v = shift (-t) w := by
  constructor
  · rintro rfl
    exact (inverse _ _).symm
  rintro rfl
  rw [compose,add_neg_cancel,unchanged]

theorem shift_choose (t : ℝ) (w : ℕ → ℝ) (q : ℕ) :
    shift t w q = ∑ r ∈ range (q+1),
      (q.choose r:ℝ)^2 * r.factorial * t^r * w (q-r) := by
  apply sum_congr rfl
  intro r _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

end
end Theory.Droplet.Cell
