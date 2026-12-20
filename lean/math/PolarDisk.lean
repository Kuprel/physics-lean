import math.DropletKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar integrals of radial densities over a disk

The area coordinate is the squared radius. An antiderivative in
that coordinate determines the planar integral with measure d²z.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Real

theorem disk_integral {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ u, 0 ≤ u → HasDerivAt g (f u) u) {r : ℝ} (hr : 0 ≤ r) :
    (∫ z : ℂ in ball 0 r, f (‖z‖^2)) = Real.pi * (g (r^2) - g 0) := by
  have h (t : ℝ) : HasDerivAt (fun s => g (s^2)/2) (t * f (t^2)) t := by
    apply (((hg _ (sq_nonneg t)).comp (h := fun x : ℝ => x^2) t ((hasDerivAt_id' t).pow 2)).div_const 2).congr_deriv
    ring
  have a : (∫ t in (0:ℝ)..r, t * f (t^2)) = g (r^2)/2 - g 0/2 := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := r)
        (fun t _ => h t) ((show Continuous (fun t => t * f (t^2)) by fun_prop).intervalIntegrable _ _)
  have e : (ball (0:ℂ) r).indicator (fun z => f (‖z‖^2)) =
      fun z : ℂ => (Iio r).indicator (fun t => f (t^2)) ‖z‖ := by
    funext z
    simp [Set.indicator]
  rw [← integral_indicator measurableSet_ball, e,
    integral_fun_norm_addHaar (volume : Measure ℂ) ((Iio r).indicator (fun t => f (t^2)))]
  simp only [Complex.finrank_real_complex, Measure.real, Complex.volume_ball,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 2-1 = 1 by rfl, pow_one]
  have m (t : ℝ) : t * (Iio r).indicator (fun t => f (t^2)) t =
      (Iio r).indicator (fun t => t * f (t^2)) t := by
    by_cases ht : t < r <;> simp [ht]
  simp_rw [m]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr, a]
  ring

end
end Theory.Droplet
