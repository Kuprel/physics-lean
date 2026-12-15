import FromAxioms.VacuumModes
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The scalar two-point boundary as a tempered distribution

Test in time and signed radial separation, with the same azimuthally
integrated 3+1 dimensional shell as VacuumModes. This includes tests
supported across the light cone or the origin. Fourier transformation
absorbs both oscillating phases. The remaining regulator is bounded by
one on the spectral quadrant, so it can be removed under the integral.
This result concerns two separation coordinates, before any further
restriction to an accelerated trajectory.
-/

namespace FromAxioms.VacuumBoundary
open MeasureTheory Set Filter Topology Real VacuumModes
open scoped FourierTransform SchwartzMap
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Test := 𝓢(Plane, ℂ)

local instance : SFinite quadrant := by unfold quadrant; infer_instance

local instance : quadrant.HasTemperateGrowth := by
  obtain ⟨n,h⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure (ℝ × ℝ)))
  exact ⟨n,h.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)⟩

def momentum : (ℝ × ℝ) ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => WithLp.toLp 2 ![(v.1 + v.2) / (2 * π), (v.2 - v.1) / (2 * π)]
    invFun := fun x => (π * (x 0 - x 1), π * (x 0 + x 1))
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro r x
      ext i
      fin_cases i <;> simp <;> ring
    left_inv := by
      intro v
      ext <;> simp <;> field_simp <;> ring
    right_inv := by
      intro x
      ext i
      fin_cases i <;> simp <;> field_simp <;> ring }

def spectrum : Test →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momentum).comp
    (SchwartzMap.fourierTransformCLM ℂ)

def boundary : Test →L[ℂ] ℂ :=
  (4 * (π : ℂ) ^ 2)⁻¹ • (SchwartzMap.integralCLM ℂ quadrant).comp spectrum

def damping (ε : ℝ) (v : ℝ × ℝ) := Complex.exp ((-ε * (v.1 + v.2) : ℝ) : ℂ)

def kernel (ε : ℝ) (x : Plane) (v : ℝ × ℝ) :=
  wave (x 0 - (ε : ℂ) * Complex.I) (x 1) v

theorem phase (ε : ℝ) (x : Plane) (v : ℝ × ℝ) :
    kernel ε x v = damping ε v *
      Complex.exp (↑(-2 * π * inner ℝ x (momentum v)) * Complex.I) := by
  have hi : inner ℝ x (momentum v) =
      x 0 * ((v.1 + v.2) / (2 * π)) + x 1 * ((v.2 - v.1) / (2 * π)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
    rfl
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [kernel, wave, damping, hi, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  linear_combination (↑v.1 + ↑v.2) * (ε : ℂ) * Complex.I_sq

theorem kernel_integrable (φ : Test) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun z : Plane × (ℝ × ℝ) => kernel ε z.1 z.2 * φ z.1)
      (volume.prod quadrant) := by
  have hg : Integrable (kernel ε 0) quadrant :=
    (two_point (z := ((0 : Plane) 0 : ℂ) - ε * Complex.I) (by simpa using he) _).1
  refine (φ.integrable.mul_prod hg).mono ?_ (ae_of_all _ fun z => ?_)
  · have hf := φ.continuous
    have hc : Continuous (fun z : Plane × (ℝ × ℝ) => kernel ε z.1 z.2 * φ z.1) := by
      unfold kernel wave
      fun_prop
    exact hc.aestronglyMeasurable
  · simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_of_eq (mul_comm _ _)


def paired (ε : ℝ) (φ : Test) : ℂ :=
  ∫ x : Plane, modes (x 0 - (ε : ℂ) * Complex.I) (x 1) * φ x

theorem transform (φ : Test) {ε : ℝ} (he : 0 < ε) :
    paired ε φ = (∫ v, damping ε v * spectrum φ v ∂quadrant) / (4 * (π : ℂ) ^ 2) := by
  have hs := integral_integral_swap (f := fun x v => kernel ε x v * φ x) (kernel_integrable φ he)
  have inner_eq (v : ℝ × ℝ) : (∫ x, kernel ε x v * φ x) = damping ε v * spectrum φ v := by
    change _ = damping ε v * 𝓕 (φ : Plane → ℂ) (momentum v)
    rw [Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [phase, mul_assoc, smul_eq_mul])
  simp_rw [inner_eq] at hs
  rw [← hs, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const, modes, div_mul_eq_mul_div]
  rfl

theorem remove_regulator (φ : Test) :
    Tendsto (fun ε => paired ε φ) (𝓝[>] (0:ℝ)) (𝓝 (boundary φ)) := by
  have hi : Integrable (spectrum φ) quadrant := (spectrum φ).integrable
  have h : Tendsto (fun ε => ∫ v, damping ε v * spectrum φ v ∂quadrant) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, spectrum φ v ∂quadrant)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖spectrum φ v‖)
      (Eventually.of_forall fun ε => ?_) ?_ hi.norm ?_
    · have hc : Continuous (damping ε) := by unfold damping; fun_prop
      exact (hc.mul (spectrum φ).continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have hε : 0 < ε := he
      rw [quadrant, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with v hv
      have h₁ : 0 < v.1 := hv.1
      have h₂ : 0 < v.2 := hv.2
      rw [norm_mul, damping, Complex.norm_exp, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    · apply ae_of_all
      intro v
      have hc : ContinuousAt (fun ε => damping ε v * spectrum φ v) 0 := by
        unfold damping
        fun_prop
      simpa [damping] using hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have heq : boundary φ = (∫ v, spectrum φ v ∂quadrant) / (4 * (π : ℂ) ^ 2) := by
    simp [boundary, SchwartzMap.integralCLM_apply, div_eq_inv_mul]
  rw [heq]
  exact (h.div_const _).congr' (eventually_mem_nhdsWithin.mono fun _ he => (transform φ he).symm)

end
end FromAxioms.VacuumBoundary
