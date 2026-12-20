import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Global estimates for the real logarithm of the gamma quotient
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set

def offset (x : ℝ) := arctan x-x

theorem offset_zero : offset 0 = 0 := by simp [offset]

theorem offset_neg (x : ℝ) : offset (-x) = -offset x := by
  rw [offset,arctan_neg,offset]
  ring

theorem offset_deriv (x : ℝ) : HasDerivAt offset (-x^2/(1+x^2)) x := by
  convert! (hasDerivAt_arctan x).sub (hasDerivAt_id' x) using 1
  field_simp
  ring

theorem derivative_bound {f d : ℝ → ℝ} (init : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (d t) t) (h : ∀ t, 0 ≤ d t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have a : Monotone f :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact h t)
  exact init.symm.le.trans (a hx)

theorem offset_nonpos {x : ℝ} (hx : 0 ≤ x) : offset x ≤ 0 := by
  have q := derivative_bound (f := fun t => -offset t) (d := fun t => -(-t^2/(1+t^2)))
    (by simp [offset_zero]) (fun t => (offset_deriv t).neg)
    (fun t => by rw [neg_div,neg_neg]; positivity) hx
  exact neg_nonneg.mp q

theorem offset_cubic {x : ℝ} (hx : 0 ≤ x) : 0 ≤ offset x + x^3/3 := by
  apply derivative_bound (f := fun t => offset t+t^3/3)
    (d := fun t => t^4/(1+t^2)) (by simp [offset_zero]) _ (fun t => by positivity) hx
  intro t
  convert! (offset_deriv t).add (((hasDerivAt_id' t).pow 3).div_const 3) using 1
  norm_num
  field_simp
  ring

theorem offset_fifth {x : ℝ} (hx : 0 ≤ x) : offset x + x^3/3 ≤ x^5/5 := by
  apply sub_nonneg.mp
  apply derivative_bound (f := fun t => t^5/5-(offset t+t^3/3))
    (d := fun t => t^6/(1+t^2)) (by simp [offset_zero]) _ (fun t => by positivity) hx
  intro t
  convert! (((hasDerivAt_id' t).pow 5).div_const 5).sub
    ((offset_deriv t).add (((hasDerivAt_id' t).pow 3).div_const 3)) using 1
  norm_num
  field_simp
  ring

theorem offset_bound (x : ℝ) : |offset x| ≤ |x|^3/3 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonpos (offset_nonpos h),abs_of_nonneg h]
    linarith [offset_cubic h]
  have a := offset_nonpos (neg_nonneg.mpr h)
  have b := offset_cubic (neg_nonneg.mpr h)
  rw [offset_neg] at a b
  rw [abs_of_nonneg (neg_nonpos.mp a),abs_of_nonpos h]
  linarith

end
end Theory.PlaneWave.BES
