import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted means of holomorphic functions on a disk

A radial integral of a holomorphic function vanishing at the center
is zero. We apply the circle mean value theorem at each interior radius.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Metric Set

theorem angular_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h : f 0 = 0) {r : ℝ} (hr : |r| < 1) :
    (∫ t in Ioo (-π) π, f (circleMap 0 r t)) = 0 := by
  have g := (hf.diffContOnCl_ball (closedBall_subset_ball hr)).circleAverage (R := r)
  rw [h, circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 r θ)), zero_add,
    show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo] at g
  exact (smul_eq_zero.mp g).resolve_left (by positivity)

theorem radial_zero (g : ℝ → ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h : f 0 = 0) : (∫ w : ℂ in ball 0 1, g ‖w‖ • f w) = 0 := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod]
  let q (p : ℝ × ℝ) := p.1 • (ball (0:ℂ) 1).indicator (fun w => g ‖w‖ • f w)
    (Complex.polarCoord.symm p)
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, q p ∂volume.prod volume) = 0
  by_cases hi : IntegrableOn q (Ioi (0:ℝ) ×ˢ Ioo (-π) π) (volume.prod volume)
  · rw [setIntegral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with r
    have e (t : ℝ) : Complex.polarCoord.symm (r,t) = circleMap 0 r t := by
      simp [circleMap, Complex.exp_mul_I]
    simp only [q, e, Set.indicator, mem_ball, dist_zero_right, norm_circleMap_zero]
    by_cases hr : |r| < 1
    · simp only [ite_eq_left hr, integral_smul, angular_zero hf h hr, smul_zero, Pi.zero_apply]
    · simp [hr]
  · exact integral_undef hi

end
end Theory.Droplet
