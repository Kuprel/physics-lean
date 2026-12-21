import math.AbelPositive
import math.AbelKernel
import math.AbelInjective

/-!
# The mass superposition reproduces the line readings

A bound by a damped exponential handles measures of unbounded
total mass. Fubini's theorem then applies to the full line.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real MassProfile LaplaceTests

variable {F : ℝ → ℝ} {μ : Measure ℝ} {t : ℝ} (r : Represents F μ)
include r

theorem integrable_kernel (t : ℝ) (h : 0 < t) : Integrable (kernel t) μ := by
  have b : Measurable (kernel t) :=
    kernel_measurable.comp (measurable_const.prodMk measurable_id)
  apply ((r.finite _ (half_pos h)).const_mul (2/t^2)).mono' b.aestronglyMeasurable
  filter_upwards [r.support] with m a
  rw [Real.norm_of_nonneg (kernel_nonneg _ _)]
  exact upper h a

theorem mixture_le (h : 0 < t) : mixture μ t ≤ 2/t^2 * F (t/2) := by
  rw [r.value _ (half_pos h),← integral_const_mul]
  exact integral_mono_ae (integrable_kernel r _ h) ((r.finite _ (half_pos h)).const_mul _)
    (r.support.mono fun _ a => upper h a)

theorem mixture_profile : Profile (mixture μ) := by
  have v := mixture_positive r.support (integrable_kernel r)
  refine ⟨v.continuous,v.nonneg,v.antitone,?_⟩
  have u : Tendsto (fun t : ℝ => 2/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have w := u.mul_const (F 1)
  rw [zero_mul] at w
  apply squeeze_zero' ((eventually_gt_atTop _).mono fun _ h => v.nonneg _ h) _ w
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x a
  have p : 0 < x := by linarith
  apply (mixture_le r p).trans
  exact mul_le_mul_of_nonneg_left
    (r.positive.antitone (show (0:ℝ) < 1 by norm_num) (half_pos p) (by linarith)) (by positivity)

theorem mixture_line (h : 0 < t) :
    Integrable (fun x => mixture μ (radius t x)) ∧
    line (mixture μ) t = π/t * F t := by
  let _ := sigma r
  let f (z : ℝ × ℝ) := kernel (radius t z.2) z.1
  have b : Measurable f :=
    kernel_measurable.comp (show Measurable (fun z : ℝ × ℝ => (radius t z.2,z.1)) by
      unfold radius; fun_prop)
  have w := swap (ν := volume) b (fun _ => kernel_nonneg _ _)
    ((r.finite _ h).const_mul (π/t)) (r.support.mono fun _ a => shell_line h a)
  rw [r.value t h,← integral_const_mul]
  exact w

end
end Theory.RadialTrace
