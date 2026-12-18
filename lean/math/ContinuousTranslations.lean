import math.ContinuousTower

/-!
# Strong derivatives of the null translations on the full circle fiber
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

open SchrodingerMath

def frequency (r a b : ℝ) (z : Circle) := r * (a * (z:ℂ).re + b * (z:ℂ).im)

theorem freq_cont (r a b : ℝ) : Continuous (frequency r a b) := by
  unfold frequency
  fun_prop

abbrev coords := LinearIsometryEquiv.refl ℂ Fiber

theorem translate (r : ℝ) (s : Bool) (a b t : ℝ) (f : Fiber) :
    D r s (move (a*t) (b*t) 0) f =
    Multiplier.act coords (freq_cont r a b).measurable t f := by
  have u : move (a*t) (b*t) 0 = shear (-(a*t:ℝ) + (b*t:ℝ) * I : ℂ) := by simp [shear]
  rw [u]
  apply Lp.ext
  filter_upwards [shear_ae r s (-(a*t:ℝ) + (b*t:ℝ) * I : ℂ) f,
    Multiplier.formula coords (freq_cont r a b).measurable t f] with z p q
  change Multiplier.act coords (freq_cont r a b).measurable t f z =
    Multiplier.phase (frequency r a b z) t * f z at q
  rw [p,q,Multiplier.phase,frequency]
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
  congr 3
  push_cast
  ring

theorem translation_rate (r : ℝ) (s : Bool) (a b : ℝ) (f g : Fiber) :
    HasDerivAt (fun t => D r s (move (a*t) (b*t) 0) f) (-I • g) 0 ↔
    ⇑g =ᵐ[σ] fun z => (frequency r a b z : ℂ) * f z := by
  simp_rw [translate]
  exact Multiplier.derivative_iff coords (freq_cont r a b).measurable f g

theorem radius (r : ℝ) (z : Circle) :
    frequency r 1 0 z ^ 2 + frequency r 0 1 z ^ 2 = r^2 := by
  have h := Complex.normSq_eq_norm_sq (z:ℂ)
  rw [Complex.normSq_apply,Circle.norm_coe] at h
  unfold frequency
  linear_combination r^2 * h


end
end Theory.ContinuousGenerators
