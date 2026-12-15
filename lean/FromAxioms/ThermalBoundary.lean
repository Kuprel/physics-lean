import FromAxioms.ThermalSpectrum

/-!
# Smearing up to the two edges of the KMS strip

The frequency multiplier at zero regulator is one plus the Planck
factor. The first term uses the vacuum estimate. The second only
requires the L¹ norm of the time test.
-/

namespace FromAxioms.ThermalBoundary
noncomputable section
open MeasureTheory Real Filter Topology VacuumModes VacuumTest TimeSmearing
  ThermalDensity ThermalSpectrum
open scoped SchwartzMap

variable (D : Separation ℝ) (f : 𝓢(ℝ, ℂ)) {β ε : ℝ}

def major (β : ℝ) (v : Mode) :=
  weight v * bound D f + density β β v * ‖f.toLp 1 volume‖

theorem major_finite (hb : 0 < β) : Integrable (major D f β) quadrant :=
  (finite_weight.mul_const _).add ((density_integrable hb hb).mul_const _)

theorem domination (hb : 0 < β) (he : 0 ≤ ε) :
    ∀ᵐ v ∂quadrant, ‖(density β ε v : ℂ) * amplitude D f v‖ ≤ major D f β v := by
  filter_upwards [energy_pos, amplitude_bound D f] with v hv hf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (density_pos hb ε hv)]
  refine (mul_le_mul_of_nonneg_right (density_mono hb he hv) (norm_nonneg _)).trans ?_
  rw [jump hb hv, add_mul, one_mul]
  exact add_le_add hf (mul_le_mul_of_nonneg_left
    (estimate (phase_unit D v) f) (density_pos hb β hv).le)

theorem measurable (β ε : ℝ) :
    AEStronglyMeasurable (fun v => (density β ε v : ℂ) * amplitude D f v) quadrant := by
  have hm : Measurable (fun v => (density β ε v : ℂ)) := by
    unfold density boltz energy
    fun_prop
  exact (hm.stronglyMeasurable.mul (amplitude_measurable D f)).aestronglyMeasurable

theorem exists_pair (hb : 0 < β) (he : 0 ≤ ε) :
    Integrable (fun v => (density β ε v : ℂ) * amplitude D f v) quadrant :=
  (major_finite D f hb).mono' (measurable D f β ε) (domination D f hb he)

theorem pair_limit (hb : 0 < β) {r : ℝ → ℝ} {δ : ℝ}
    (hl : Tendsto r (𝓝[>] 0) (𝓝 δ)) (hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ r t) :
    Tendsto (fun t => pair D f β (r t)) (𝓝[>] 0) (𝓝 (pair D f β δ)) := by
  unfold pair
  refine Tendsto.div_const (tendsto_integral_filter_of_dominated_convergence (major D f β)
    (Eventually.of_forall fun t => measurable D f β (r t)) ?_ (major_finite D f hb) ?_) _
  · exact hn.mono fun t ht => domination D f hb ht
  filter_upwards with v
  have hc : Continuous (fun ε => (density β ε v : ℂ) * amplitude D f v) := by
    unfold density boltz
    simp only [div_eq_mul_inv]
    fun_prop
  exact (hc.tendsto δ).comp hl

variable (hb : 0 < β) (he : 0 ≤ ε)

def weighted (hb : 0 < β) (he : 0 ≤ ε) : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∫ v, (density β ε v : ℂ) * amplitude D g v ∂quadrant
  map_add' g k := by
    rw [← integral_add (exists_pair D g hb he) (exists_pair D k hb he)]
    apply integral_congr_ae
    filter_upwards with v
    rw [← mul_add]
    congr 1
    simp only [amplitude, coefficient, add_apply, mul_add]
    exact integral_add (TimeSmearing.integrable (phase_cont D v) (phase_unit D v) g)
      (TimeSmearing.integrable (phase_cont D v) (phase_unit D v) k)
  map_smul' c g := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    simp [amplitude, coefficient, mul_left_comm, integral_const_mul]

theorem weighted_continuous : Continuous (weighted D hb he) := by
  apply continuous_of_tendsto_nhds_zero
  apply squeeze_zero_norm (a := fun g => (∫ v, weight v ∂quadrant) * bound D g +
    (∫ v, density β β v ∂quadrant) * ‖g.toLp 1 volume‖)
  · intro g
    have h := integral_mono_ae (exists_pair D g hb he).norm (major_finite D g hb)
      (domination D g hb he)
    simp only [major] at h
    rw [integral_add (finite_weight.mul_const _) ((density_integrable hb hb).mul_const _),
      integral_mul_const, integral_mul_const] at h
    exact (norm_integral_le_integral_norm _).trans h
  · have h : Continuous (fun g : 𝓢(ℝ, ℂ) => (∫ v, weight v ∂quadrant) * bound D g +
        (∫ v, density β β v ∂quadrant) * ‖g.toLp 1 volume‖) :=
      (continuous_const.mul (SchwartzMap.continuous_toLp.comp (fourth D.u).continuous).norm).add
        (continuous_const.mul SchwartzMap.continuous_toLp.norm)
    simpa [bound, SchwartzMap.norm_toLp_one] using h.tendsto 0

def contribution : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  (4 * (π : ℂ)^2)⁻¹ • (⟨weighted D hb he, weighted_continuous D hb he⟩ : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)

theorem contribution_apply : contribution D hb he f = pair D f β ε := by
  rw [pair, div_eq_inv_mul]
  rfl

end
end FromAxioms.ThermalBoundary
