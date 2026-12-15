import FromAxioms.VacuumTest

/-!
# The boundary distribution, including null separations

Construct a continuous complex-linear functional on the Schwartz space.
Fubini at positive regulator and an integrable frequency bound identify
the limit without restricting the support of the test at the light cone.
-/

namespace FromAxioms.VacuumBoundary
noncomputable section
open MeasureTheory Set Filter Topology VacuumModes VacuumTest TimeSmearing
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  (D : Separation E)

def raw : 𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ v, amplitude D f v ∂quadrant
  map_add' f g := by
    rw [← integral_add (finite D f) (finite D g)]
    apply integral_congr_ae
    filter_upwards with v
    simp only [amplitude, coefficient, add_apply, mul_add]
    exact integral_add (TimeSmearing.integrable (phase_cont D v) (phase_unit D v) f)
      (TimeSmearing.integrable (phase_cont D v) (phase_unit D v) g)
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    simp [amplitude, coefficient, mul_left_comm, integral_const_mul]

theorem raw_bound (f : 𝓢(E, ℂ)) :
    ‖raw D f‖ ≤ (∫ v, weight v ∂quadrant) * bound D f := by
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (finite D f).norm (finite_weight.mul_const _) (amplitude_bound D f))

theorem raw_continuous : Continuous (raw D) := by
  apply continuous_of_tendsto_nhds_zero
  apply squeeze_zero_norm (raw_bound D)
  have h : Continuous (fun f : 𝓢(E, ℂ) => (∫ v, weight v ∂quadrant) * bound D f) :=
    continuous_const.mul (SchwartzMap.continuous_toLp.comp (fourth D.u).continuous).norm
  simpa [bound, SchwartzMap.norm_toLp_one] using h.tendsto 0

def distribution : 𝓢(E, ℂ) →L[ℂ] ℂ :=
  (4 * (Real.pi : ℂ)^2)⁻¹ • (⟨raw D, raw_continuous D⟩ : 𝓢(E, ℂ) →L[ℂ] ℂ)

theorem apply_test (f : 𝓢(E, ℂ)) :
    distribution D f = (∫ v, amplitude D f v ∂quadrant) / (4 * (Real.pi : ℂ)^2) := by
  rw [div_eq_inv_mul]
  rfl

def damping (ε : ℝ) (v : ℝ × ℝ) := wave (-(ε : ℂ) * Complex.I) 0 v

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem separate (ε : ℝ) (v : ℝ × ℝ) (x : E) :
    wave ((D.t x : ℂ) - ε * Complex.I) (D.r x) v = damping ε v * phase D v x := by
  rcases v with ⟨p,q⟩
  simp only [damping, phase, frequency, ← Complex.exp_add, Complex.ofReal_zero]
  congr 1
  ring

theorem damping_norm {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ v ∂quadrant, ‖damping ε v‖ ≤ 1 := by
  filter_upwards [admissible] with v hv
  rcases v with ⟨p,q⟩
  simp only at hv
  simp [damping, frequency, Complex.norm_exp]
  nlinarith [hv.1, hv.2]

local instance : SigmaFinite quadrant := by unfold quadrant; infer_instance

theorem fubini (f : 𝓢(E, ℂ)) {ε : ℝ} (he : 0 < ε) :
    (∫ x, modes ((D.t x : ℂ) - ε * Complex.I) (D.r x) * f x) =
      (∫ v, damping ε v * amplitude D f v ∂quadrant) / (4 * (Real.pi : ℂ)^2) := by
  have hk : Integrable (damping ε) quadrant :=
    (two_point (z := -(ε : ℂ) * Complex.I) (by simpa using he) 0).1
  let F := fun x v => damping ε v * (phase D v x * f x)
  have hi : Integrable (Function.uncurry F) (volume.prod quadrant) := by
    have ht := D.ht
    have hr := D.hr
    apply (f.integrable.norm.mul_prod hk.norm).mono'
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F damping phase wave
      fun_prop
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul, phase_unit, one_mul]
    exact le_of_eq (mul_comm _ _)
  have h v : damping ε v * amplitude D f v = ∫ x, F x v := (integral_const_mul _ _).symm
  simp_rw [h]
  rw [← integral_integral_swap (f := F) hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [modes, div_mul_eq_mul_div, ← integral_mul_const]
  simp_rw [separate D, mul_assoc]
  rfl

theorem limit (f : 𝓢(E, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x, modes ((D.t x : ℂ) - ε * Complex.I) (D.r x) * f x)
      (𝓝[>] 0) (𝓝 (distribution D f)) := by
  have h : Tendsto (fun ε : ℝ => ∫ v, damping ε v * amplitude D f v ∂quadrant)
      (𝓝[>] 0) (𝓝 (∫ v, amplitude D f v ∂quadrant)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖amplitude D f v‖)
    · filter_upwards with ε
      have hc : Continuous (damping ε) := by unfold damping wave; fun_prop
      exact (hc.stronglyMeasurable.mul (amplitude_measurable D f)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      filter_upwards [damping_norm (show 0 < ε from he)] with v hv
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    · exact (finite D f).norm
    · filter_upwards with v
      have hc : Continuous (fun ε => damping ε v * amplitude D f v) := by
        unfold damping wave
        fun_prop
      simpa [damping, wave] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [apply_test]
  refine (h.div_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he using (fubini D f he).symm

open VacuumNormalization

local instance : (volume : Measure Event).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def vacuum := distribution spacetime

/-- No support restriction is placed on `f`, including at the vertex
of the light cone. The prescribed order is `t - i ε`. -/
theorem spacetime_limit (f : 𝓢(Event, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x : Event, ordered (1 / (4 * Real.pi^2)) ε ‖x.2‖ x.1 * f x)
      (𝓝[>] 0) (𝓝 (vacuum f)) := by
  refine (limit spacetime f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (· * f x) (modes_eq he ‖x.2‖ x.1)

/-- The canonical equal-time test fixes both the coefficient and the
entire spacetime boundary value. The derivative in the contact term
is taken before the regulator is removed. -/
theorem canonical (A : ℝ) (g : 𝓢(Space, ℂ)) (hn : g 0 ≠ 0)
    (W : 𝓢(Event, ℂ) →L[ℂ] ℂ) :
    (Tendsto (contact A g) (𝓝[>] 0) (𝓝 (-Complex.I * g 0)) ∧
      ∀ f : 𝓢(Event, ℂ), Tendsto
        (fun ε : ℝ => ∫ x : Event, ordered A ε ‖x.2‖ x.1 * f x) (𝓝[>] 0) (𝓝 (W f))) ↔
    A = 1 / (4 * Real.pi^2) ∧ W = vacuum := by
  rw [canonical_iff A g g.integrable g.continuous.continuousAt hn]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, ContinuousLinearMap.ext fun f => tendsto_nhds_unique (h f) (spacetime_limit f)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, spacetime_limit⟩

end
end FromAxioms.VacuumBoundary
