import math.EventSaturationMargin
import math.EventNarrowBump

/-!
# Compact support and a quadratic margin

Multiplying the tangent polynomial by a smooth cutoff and by
1/(1+n t²) preserves the one-sided inequality. The resulting
margin dominates t² throughout the support.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

def main (n : ℕ) (t : ℝ) := b t*peak t*fade n t
def grad (n : ℕ) (t : ℝ) :=
  (b₁*peak t+b t*slope t)*fade n t+b t*peak t*(-2*n*t*fade n t^2)

theorem derivative (n : ℕ) (t : ℝ) : HasDerivAt (main n) (grad n t) t := by
  have g : HasDerivAt b b₁ t := by
    apply (((hasDerivAt_id' t).const_mul b₁).const_add _).congr_deriv
    rw [mul_one]
  exact (g.mul (peak_deriv t)).mul (fade_deriv n t)

theorem envelope {t : ℝ} (h : |t| ≤ 1) : peak t ≤ 1-t^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at u
  rw [peak,cap,Shell.cut,max_eq_left (sub_nonneg.mpr u)]
  exact pow_le_of_le_one (sub_nonneg.mpr u) (sub_le_self _ (sq_nonneg t)) (by decide)

theorem left {t : ℝ} (n : ℕ) (h : |t| ≤ 1) :
    0 ≤ P t*(t*b t*slope t*fade n t) := by
  have u : t*b t*slope t = 4*t^2*(-b t)*cap t := by unfold slope; ring
  rw [u]
  have m := (rangeP h).1
  have v := neg_pos.mpr (rangeB h).1
  have c : 0 ≤ cap t := le_max_right _ _
  have w := (rangeFade n t).1
  positivity

theorem right {t : ℝ} (n : ℕ) (h : |t| ≤ 1) :
    0 ≤ P t*(2*n*t^2*(-b t)*peak t*fade n t^2) := by
  have m := (rangeP h).1
  have v := neg_pos.mpr (rangeB h).1
  have d := (height t).1
  positivity

theorem bound {t : ℝ} (n : ℕ) (h : |t| ≤ 1) :
    t^2 ≤ 1+t*main n t + P t*(main n t+t*grad n t) := by
  have w : peak t * fade n t ≤ 1-t^2 :=
    (mul_le_of_le_one_right (height t).1 (rangeFade n t).2).trans (envelope h)
  have c := mul_nonneg (grazing h) (mul_nonneg (height t).1 (rangeFade n t).1.le)
  rw [main,grad]
  linarith only [w,c,left n h,right n h]

def basic (n : ℕ) : jets 20 := by
  refine ⟨fun r => (main n (r-20),grad n (r-20)),?_,fun r => ?_,fun r h => ?_⟩
  · unfold main grad b peak slope cap Shell.cut fade
    fun_prop (disch := intros; positivity)
  · simpa only [Function.comp_def,mul_one] using!
      (derivative n (r-20)).comp (h:=fun r => r-20) r ((hasDerivAt_id' r).sub_const 20)
  have c : 1 ≤ |r-20| := le_of_not_gt fun k => h
    ⟨by linarith only [(abs_lt.mp k).1],by linarith only [(abs_lt.mp k).2]⟩
  simp [main,grad,(edge _ c).1,(edge _ c).2]

theorem value (n : ℕ) (r : ℝ) :
    (basic n).val r = (main n (r-20),grad n (r-20)) := rfl

theorem fixed (n : ℕ) : (basic n).val 20 = (-1/8020, b₁) := by
  norm_num [value,main,grad,b,peak,slope,cap,Shell.cut,fade]

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
