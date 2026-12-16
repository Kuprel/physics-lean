import FromAxioms.PairingWallis

/-! # The constant in the critical-temperature integral -/
namespace FromAxioms.Pairing
open MeasureTheory Real Set Filter Topology
noncomputable section

def logKernel (x : ℝ) := log x * exp (-x)
def primitive (x : ℝ) := log x * (1-exp (-x))

theorem euler :
    (∫ x in Ioi (0:ℝ), logKernel x) = -eulerMascheroniConstant := by
  have hd := (Complex.hasDerivAt_GammaIntegral (s := ((1:ℝ) : ℂ)) (by norm_num)).real_of_complex
  have he : (fun x : ℝ => (Complex.GammaIntegral ↑x).re) =ᶠ[𝓝 (1:ℝ)] Real.Gamma := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
    exact congrArg Complex.re (Complex.Gamma_eq_integral
      (s := (x : ℂ)) (by simpa using hx)).symm
  have h := (hd.congr_of_eventuallyEq he.symm).deriv
  simp only [Complex.ofReal_one, sub_self, Complex.cpow_zero, one_mul,
    ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] at h
  rw [Real.eulerMascheroniConstant_eq_neg_deriv,neg_neg,h]
  rfl

theorem log_int : IntegrableOn logKernel (Ioi 0) := by
  by_contra hn
  have e := euler
  rw [integral_undef hn] at e
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem base_finite {R : ℝ} (hr : 0 ≤ R) : IntervalIntegrable base volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine Integrable.mono' (integrableOn_const (C := (1:ℝ)) (by simp))
    (by apply Measurable.aestronglyMeasurable; unfold base; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (base_bound hx.1).1]
  exact (base_bound hx.1).2

theorem primitive_cont {R : ℝ} : ContinuousOn primitive (Icc 0 R) := by
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · subst x
    rw [ContinuousWithinAt,show primitive 0 = 0 by simp [primitive]]
    have hc : Tendsto (fun y : ℝ => ‖y * log y‖) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      simpa using ((Real.continuous_mul_log.norm).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Icc 0 R))
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos : 0 ≤ 1-exp (-y) := sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr hy.1))
    rw [primitive,norm_mul,norm_mul,Real.norm_of_nonneg hpos,
      Real.norm_of_nonneg hy.1, mul_comm y]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-y)]) (norm_nonneg _)
  · have hn : x ≠ 0 := h.ne'
    apply ContinuousAt.continuousWithinAt
    unfold primitive
    fun_prop

theorem finite_base {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, base x) = primitive R - ∫ x in (0:ℝ)..R, logKernel x := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 R) :
      HasDerivAt primitive (base x + logKernel x) x := by
    unfold primitive base logKernel
    convert! (Real.hasDerivAt_log hx.1.ne').mul
      (((hasDerivAt_id' x).neg.exp).const_sub 1) using 1
    simp only [Pi.neg_apply]
    ring
  have hi : IntervalIntegrable logKernel volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (log_int.mono_set Ioc_subset_Ioi_self)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
    primitive_cont hd ((base_finite hr).add hi)
  rw [intervalIntegral.integral_add (base_finite hr) hi,
    show primitive 0 = 0 by simp [primitive],sub_zero] at e
  exact eq_sub_of_add_eq e

theorem base_limit :
    Tendsto (fun R => (∫ x in (0:ℝ)..R, base x) - log R) atTop (𝓝 eulerMascheroniConstant) := by
  have hk : Tendsto (fun R => logKernel R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => R^1 * exp (-R)) ?_
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
    rw [logKernel,Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hr) (exp_pos _).le), pow_one]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (exp_pos _).le
  have h := hk.neg.sub (intervalIntegral_tendsto_integral_Ioi 0 log_int tendsto_id)
  rw [euler,neg_zero,zero_sub,neg_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
  rw [finite_base hr]
  unfold primitive logKernel
  simp only [id_eq]
  ring

def thermal (R : ℝ) := ∫ x in (0:ℝ)..R, Real.tanh (x/2)/x

theorem kernel (x : ℝ) : Real.tanh (x/2)/x = base x - correction x := by
  have hx : exp (x/2) * exp (x/2) = exp x := by rw [← exp_add,add_halves]
  have he := exp_pos (x/2)
  have he' := exp_pos (-x)
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,exp_neg (x/2),correction,base,
    exp_neg x, ← hx]
  by_cases hz : x = 0
  · simp [hz]
  field_simp
  ring

theorem thermal_limit :
    Tendsto (fun R => thermal R - log R) atTop
      (𝓝 (eulerMascheroniConstant - log (π/2))) := by
  have h := base_limit.sub (intervalIntegral_tendsto_integral_Ioi 0 correction_int tendsto_id)
  rw [correction_integral] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    (correction_int.mono_set Ioc_subset_Ioi_self)
  simp only [thermal,kernel,intervalIntegral.integral_sub (base_finite hr) hi,id_eq]
  ring
end
end FromAxioms.Pairing
