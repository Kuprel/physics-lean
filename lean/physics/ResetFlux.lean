import math.ResetFlux
import physics.ResetMode

/-!
# Removing the short-distance regulator in the local reset stress

At coincident arguments the two derivatives combine to a removable
singularity. Prove both the sign and a bound uniform in the range R.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def flux (R v : ℝ) := (∫ w in (0:ℝ)..1, integrand R v w) / mass

theorem flux_cont (R : ℝ) : Continuous (flux R) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (integrand_cont R) 0 1).div_const mass

theorem flux_bounds (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ flux R v ∧ flux R v ≤ 1/π/mass := by
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg zero_le_one
    (fun w hw => (limits R hv hw).1)) mass_pos.le,
    div_le_div_of_nonneg_right ?_ mass_pos.le⟩
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((section_cont R v).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := 1/π)) (fun w hw => (limits R hv hw).2)
  simpa using he

theorem remove (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => (∫ w in (0:ℝ)..1, regular R d (v-w)*wedge v w) / mass)
      (𝓝[>] 0) (𝓝 (flux R v)) := by
  apply Tendsto.div_const
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1/π)
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hc : Continuous (fun w => regular R d (v-w)*wedge v w) :=
      ((regular_cont R hd).comp (continuous_const.sub continuous_id)).mul
        ((continuous_const.mul rate_cont).sub (continuous_const.mul pulse_cont))
    exact hc.aestronglyMeasurable
  · filter_upwards with d
    filter_upwards with w hw
    rw [uIoc_of_le zero_le_one] at hw
    have hc := Ioc_subset_Icc_self hw
    have ht := limits R hv hc
    rw [damped R hv hc,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (by positivity))]
    exact (mul_le_of_le_one_right ht.1 (div_le_one_of_le₀
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))).trans ht.2
  · exact intervalIntegrable_const
  · have ha : ∀ᵐ w : ℝ ∂volume, w ≠ v := by simp [ae_iff]
    filter_upwards [ha] with w hn hw
    rw [uIoc_of_le zero_le_one] at hw
    simp_rw [damped R hv (Ioc_subset_Icc_self hw)]
    have hp := pow_ne_zero 2 (sub_ne_zero.mpr hn.symm)
    have hc : ContinuousAt (fun d : ℝ =>
        integrand R v w * ((v-w)^2/((v-w)^2+d^2))) 0 := by
      exact continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.pow _)) (by simpa using hp))
    simpa [hp] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

end
end Theory.LocalReset
