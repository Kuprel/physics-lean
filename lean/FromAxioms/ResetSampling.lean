import FromAxioms.ResetProbes

/-!
# The mode is a unit vector and the Poisson probes sample it

Both statements hold in position space on the whole real line.
The mode is continuous across both cuts.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def orbital (R : ℝ) : H := asVec fun y => (localMode R y : ℂ)
def sample (R a s : ℝ) := ∫ y : ℝ, localMode R y * poisson a (y-s)

variable {R a : ℝ}

theorem mode_cont (hr : 0 < R) : Continuous (localMode R) := by
  have he := chart_x hr 0
  have hf := chart_x hr 1
  rw [(ends hr).1] at he
  rw [(ends hr).2] at hf
  apply continuous_indicator
  · rw [frontier_Icc zero_le_one]
    rintro s (rfl|hs)
    · simp [envelope,he,pulse,q]
    · rw [mem_singleton_iff] at hs
      simp [envelope,hs,hf,pulse,q]
  rw [isClosed_Icc.closure_eq]
  have hc : ContinuousOn (chart R) (Icc (0:ℝ) 1) := fun s hs =>
    (chart_rate hr hs).continuousAt.continuousWithinAt
  exact (pulse_cont.comp_continuousOn hc).div
    (continuousOn_const.mul ((J_cont R).comp_continuousOn hc)).sqrt
    (fun s _ => (sqrt_pos.mpr (mul_pos mass_pos (positive hr _))).ne')

theorem mode_compact (R : ℝ) : HasCompactSupport (localMode R) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset

theorem orbital_ae (hr : 0 < R) :
    ⇑(orbital R) =ᵐ[volume] fun y => (localMode R y : ℂ) :=
  asVec_ae ((Complex.continuous_ofReal.comp (mode_cont hr)).memLp_of_hasCompactSupport
    ((mode_compact R).comp_left (show ((0:ℝ):ℂ) = 0 by simp)))

theorem on_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ y ∉ Icc (0:ℝ) 1, f y = 0) :
    (∫ y, f y) = ∫ y in (0:ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

theorem orbital_unit (hr : 0 < R) : ⟪orbital R,orbital R⟫_ℂ = 1 := by
  rw [L2.inner_def]
  trans ∫ y, ((localMode R y ^ 2 : ℝ) : ℂ)
  · apply integral_congr_ae
    filter_upwards [orbital_ae hr] with y hy
    rw [hy,RCLike.inner_apply,Complex.conj_ofReal,sq,Complex.ofReal_mul]
  have hh (y : ℝ) (hy : y ∉ Icc (0:ℝ) 1) : localMode R y ^ 2 = 0 := by
    simp [localMode,hy]
  rw [integral_complex_ofReal,on_slab hh,normalized hr]
  simp

theorem sample_inner (hr : 0 < R) (ha : 0 < a) (s : ℝ) :
    ⟪probe a s,orbital R⟫_ℂ = (sample R a s : ℂ) := by
  rw [sample,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [orbital_ae hr,probe_ae ha s] with y hf hk
  simp [RCLike.inner_apply,hf,hk]

theorem sample_scale (R : ℝ) (ha : 0 < a) (s : ℝ) :
    sample R a s = (∫ t, localMode R (s+a*t) * (1+t^2)⁻¹) / π := by
  let F := fun y => localMode R y * poisson a (y-s)
  have h := Measure.integral_comp_mul_left (fun t => F (s+t)) a
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr ha),smul_eq_mul] at h
  have he (t : ℝ) : localMode R (s+a*t)*(1+t^2)⁻¹ = (a*π)*F (s+a*t) := by
    unfold F poisson
    rw [add_sub_cancel_left]
    have hp : 0 < a^2 + (a*t)^2 := by positivity
    field_simp
  simp_rw [he]
  change (∫ y, F y) = _
  rw [integral_const_mul,h]
  field_simp

theorem sample_limit (hr : 0 < R) (s : ℝ) :
    Tendsto (fun a => sample R a s) (𝓝[>] 0) (𝓝 (localMode R s)) := by
  obtain ⟨C,hC⟩ := (mode_compact R).exists_bound_of_continuous (mode_cont hr)
  have h : Tendsto (fun a => ∫ t : ℝ, localMode R (s+a*t)*(1+t^2)⁻¹)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, localMode R s*(1+t^2)⁻¹)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => C * (1+t^2)⁻¹)
    · filter_upwards with a
      exact (((mode_cont hr).comp (show Continuous (fun t : ℝ => s+a*t) by fun_prop)).mul
        (show Continuous (fun t : ℝ => (1+t^2)⁻¹) from (show Continuous (fun t : ℝ => 1+t^2) by fun_prop).inv₀ (fun t => by dsimp; positivity))).aestronglyMeasurable
    · filter_upwards with a
      filter_upwards with t
      rw [norm_mul,Real.norm_eq_abs (1+t^2)⁻¹,abs_of_nonneg (by positivity : 0 ≤ (1+t^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · exact integrable_inv_one_add_sq.const_mul _
    · filter_upwards with t
      have hc : Continuous (fun a : ℝ => localMode R (s+a*t)*(1+t^2)⁻¹) :=
        ((mode_cont hr).comp (by fun_prop)).mul continuous_const
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := h.div_const π
  rw [integral_const_mul,integral_univ_inv_one_add_sq,mul_div_cancel_right₀ _ pi_pos.ne'] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (sample_scale R hd s).symm


end
end FromAxioms.LocalReset
