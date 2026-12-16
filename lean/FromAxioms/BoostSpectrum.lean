import FromAxioms.BoostLaplace

/-!
# A positive-frequency boundary value in a null coordinate

Use inertial waves exp(−iku) with k > 0. A positive-frequency
distribution pairs to zero with every Schwartz test whose Fourier
transform vanishes on [0,∞). The pairing is bilinear. To avoid dividing
by k at the origin, dilate the test argument continuously from zero to
u and use the Laplace integral only on the derivative.
-/
namespace FromAxioms.BoostSpectrum
noncomputable section
open MeasureTheory Complex Set Filter Topology BoostLaplace
open scoped SchwartzMap FourierTransform

abbrev Test := 𝓢(ℝ, ℂ)
def Negative (f : Test) : Prop := ∀ k : ℝ, 0 ≤ k → 𝓕 (⇑f) k = 0
def Positive (g : ℝ → ℂ) : Prop :=
  ∀ f : Test, Negative f → Integrable (fun u => g u * f u) ∧ ∫ u, g u * f u = 0

variable {ε t k : ℝ} {f : Test}

theorem mean_zero (hf : Negative f) : ∫ u, f u = 0 := by
  simpa [Real.fourier_real_eq_integral_exp_smul] using hf 0 le_rfl

theorem moment_integrable (f : Test) : Integrable (fun u : ℝ => u • f u) := by
  apply (f.integrable_pow_mul volume 1).mono'
    (show Continuous (fun u : ℝ => u • f u) by fun_prop).aestronglyMeasurable
  exact ae_of_all _ fun u => by simp

theorem moment_zero (hf : Negative f) (hk : 0 < k) :
    ∫ u : ℝ, Complex.exp (-(I * k * u)) * (u * f u) = 0 := by
  let x := k / (2*Real.pi)
  have hx : 0 < x := by unfold x; positivity
  have he : 𝓕 (⇑f) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds hx] with v hv using hf v (le_of_lt hv)
  have hd := he.deriv_eq
  rw [Real.deriv_fourier f.integrable (moment_integrable f),deriv_const',
    Real.fourier_real_eq_integral_exp_smul] at hd
  dsimp only at hd
  apply mul_left_cancel₀ (show -2 * (Real.pi:ℂ) * I ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  rw [mul_zero,← hd,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have e : ((-2 * Real.pi * u * x : ℝ):ℂ) * I = -(I*k*u) := by
    unfold x
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  simp only [e,smul_eq_mul]
  ring

def z (ε u : ℝ) : ℂ := ε + I * u
def wave (s ε u : ℝ) := z ε u ^ power s

@[simp] theorem re_z (ε u : ℝ) : (z ε u).re = ε := by simp [z]

theorem slit (he : 0 < ε) (u : ℝ) : z ε u ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simpa using he))

theorem continuous_power (he : 0 < ε) (a : ℂ) : Continuous (fun u => z ε u ^ a) := by
  rw [continuous_iff_continuousAt]
  intro u
  have h : DifferentiableAt ℂ (fun w : ℂ => w^a) (z ε u) :=
    differentiableAt_id.cpow_const (slit he u)
  exact h.continuousAt.comp (show ContinuousAt (z ε) u by unfold z; fun_prop)

theorem bound (s : ℝ) (he : 0 < ε) (u : ℝ) :
    ‖wave s ε u‖ ≤ Real.exp (Real.pi * |s|) := by
  have hn : z ε u ≠ 0 := fun e => by have h := re_z ε u; rw [e,zero_re] at h; exact he.ne h
  rw [wave,norm_cpow_of_ne_zero hn]
  simp only [power,I_mul_re,I_mul_im,ofReal_im,ofReal_re,neg_zero,Real.rpow_zero,one_div,
    ← Real.exp_neg,Real.exp_le_exp]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)

def factor (s : ℝ) := power s * I / Gamma (1-power s)
def slope (s ε t u : ℝ) := factor s * integral s (z ε (t*u)) * u

theorem derivative (s : ℝ) (he : 0 < ε) (t u : ℝ) :
    HasDerivAt (fun r => wave s ε (r*u)) (slope s ε t u) t := by
  have hd := (((hasDerivAt_id' (t:ℂ)).mul_const (u:ℂ)).const_mul I).const_add (ε:ℂ)
  have hs : (ε:ℂ) + I*(t*u) ∈ slitPlane := by simpa [z] using slit he (t*u)
  have h := (hd.cpow_const (c := power s) hs).comp_ofReal
  simp only [wave,z,ofReal_mul]
  convert h using 1
  rw [slope,formula _ (by simpa using he),factor]
  simp only [z,ofReal_mul]
  field_simp [gamma_ne s]


theorem estimate (s ε t u : ℝ) :
    ‖slope s ε t u‖ ≤ (‖factor s‖ * (∫ k in Ioi (0:ℝ), Real.exp (-ε*k))) * ‖u‖ := by
  rw [slope,norm_mul,norm_mul,Complex.norm_real]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [BoostLaplace.integral,norm_kernel,re_z] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ))) (kernel s (z ε (t*u))))

theorem slope_continuous (s : ℝ) (he : 0 < ε) (t : ℝ) : Continuous (slope s ε t) := by
  have hi : Continuous (fun u => integral s (z ε u)) := by
    have h : (fun u => integral s (z ε u)) = fun u => z ε u ^ (power s-1) * Gamma (1-power s) :=
      funext fun _ => formula _ (by simpa using he)
    rw [h]
    exact (continuous_power he _).mul continuous_const
  exact (continuous_const.mul (hi.comp (continuous_const.mul continuous_id))).mul continuous_ofReal

def sample (s ε : ℝ) (f : Test) (t : ℝ) : ℂ := ∫ u, wave s ε (t*u) * f u

theorem sample_deriv (s : ℝ) (he : 0 < ε) (f : Test) (t : ℝ) :
    HasDerivAt (sample s ε f) (∫ u, slope s ε t u * f u) t := by
  have h (v : ℝ) : Continuous (fun u => wave s ε (v*u) * f u) :=
    ((continuous_power he (power s)).comp (continuous_const.mul continuous_id)).mul f.continuous
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v u => wave s ε (v*u) * f u) (F' := fun v u => slope s ε v u * f u)
    (univ_mem : univ ∈ 𝓝 t) (Eventually.of_forall fun v => (h v).aestronglyMeasurable)
    ((f.integrable.norm.const_mul (Real.exp (Real.pi * |s|))).mono'
      (h t).aestronglyMeasurable (ae_of_all _ fun u => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (bound s he _) (norm_nonneg _)))
    ((slope_continuous s he t).mul f.continuous).aestronglyMeasurable
    (by
      refine ae_of_all _ fun u v _ => ?_
      rw [norm_mul,pow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (estimate s ε _ _) (norm_nonneg _))
    ((f.integrable_pow_mul volume 1).const_mul
      (‖factor s‖ * (∫ k in Ioi (0:ℝ), Real.exp (-ε*k))))
    (ae_of_all _ fun u v _ => (derivative s he v u).mul_const (f u))
  exact hd.2

theorem slope_zero (s : ℝ) (he : 0 < ε) (ht : 0 < t) (hf : Negative f) :
    ∫ u, slope s ε t u * f u = 0 := by
  let F := fun (u k : ℝ) => kernel s (z ε (t*u)) k * (u * f u)
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    have hme : Measurable (Function.uncurry F) := by
      unfold F Function.uncurry kernel weight z
      fun_prop
    apply ((moment_integrable f).norm.mul_prod
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0)).mono' hme.aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    simp only [Function.uncurry,F,norm_mul,norm_kernel,re_z,Complex.norm_real,norm_smul]
    exact le_of_eq (mul_comm _ _)
  have ez : (∫ u, ∫ k in Ioi (0:ℝ), F u k) = 0 := by
    rw [integral_integral_swap hF]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    change 0 < k at hk
    have e (u : ℝ) : F u k = kernel s ε k *
        (Complex.exp (-(I * (↑(t*k) : ℂ) * u)) * (u * f u)) := by
      have h : -(z ε (t*u) * k) = -((ε:ℂ)*k) + -(I * (↑(t*k) : ℂ) * u) := by
        unfold z
        push_cast
        ring
      simp only [F,kernel,h,Complex.exp_add,mul_assoc]
    simp_rw [e]
    rw [integral_const_mul,moment_zero hf (mul_pos ht hk),mul_zero]
    rfl
  rw [← mul_zero (factor s),← ez,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [slope,BoostLaplace.integral,F,integral_mul_const]
  ring


theorem regular (s : ℝ) (he : 0 < ε) (hf : Negative f) :
    ∫ u, wave s ε u * f u = 0 := by
  have h : Continuous (sample s ε f) := continuous_iff_continuousAt.mpr fun t =>
    (sample_deriv s he f t).continuousAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := sample s ε f)
    (f' := fun _ => 0) zero_le_one h.continuousOn
    (fun t ht => by rw [← slope_zero s he ht.1 hf]; exact sample_deriv s he f t)
    (intervalIntegrable_const)
  simpa [sample,integral_const_mul,mean_zero hf] using e.symm

theorem boundary (s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun ε => wave s ε u) (𝓝[>] 0) (𝓝 (wave s 0 u)) := by
  have hs : z 0 u ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa [z] using hu))
  have h : ContinuousAt (fun ε => wave s ε u) 0 :=
    (show ContinuousAt (fun ε => z ε u) 0 by unfold z; fun_prop).cpow continuousAt_const hs
  exact h.continuousWithinAt.tendsto

theorem positive (s : ℝ) : Positive (wave s 0) := by
  intro f hf
  let B := fun u => Real.exp (Real.pi * |s|) * ‖f u‖
  let F := fun (ε u : ℝ) => wave s ε u * f u
  have hi : Integrable B := f.integrable.norm.const_mul _
  have hB : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᵐ u, ‖F ε u‖ ≤ B u := by
    filter_upwards [self_mem_nhdsWithin] with ε he
    refine ae_of_all _ fun u => ?_
    rw [show F ε u = wave s ε u * f u from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (bound s he _) (norm_nonneg _)
  have hme (ε : ℝ) : AEStronglyMeasurable (F ε) volume := by
    have hw : Measurable (wave s ε) := by
      unfold wave
      simp only [cpow_def]
      refine Measurable.ite (measurableSet_eq_fun (by unfold z; fun_prop) measurable_const)
        measurable_const ?_
      unfold z
      fun_prop
    exact (hw.mul f.continuous.measurable).aestronglyMeasurable
  have h0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff]
  have hl : ∀ᵐ u, Tendsto (fun ε => F ε u) (𝓝[>] 0) (𝓝 (F 0 u)) := by
    filter_upwards [h0] with u hu using (boundary s hu).mul_const _
  refine ⟨hi.mono' (hme 0) ?_, ?_⟩
  · filter_upwards [h0] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_of_tendsto (boundary s hu).norm
      (eventually_nhdsWithin_of_forall fun _ he => bound s he u)) (norm_nonneg _)
  · have h := tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hme) hB hi hl
    apply tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with ε he using regular s he hf

end
end FromAxioms.BoostSpectrum
