import math.GasProjection

/-!
# The unconditioned boundary law and the observed half-period
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

scoped instance circle_probability : IsProbabilityMeasure (volume : Measure Circle₁) where
  measure_univ := by rw [AddCircle.measure_univ, ENNReal.ofReal_one]

def start : ℝ := -1/4

def rep (x : Circle₁) : ℝ := (AddCircle.equivIco 1 start x).val

@[fun_prop] theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 start).measurable

theorem rep_mk {x : ℝ} (hx : x ∈ Ico start (start+1)) : rep (↑x) = x := by
  unfold rep
  rw [AddCircle.equivIco_coe_eq hx]

def window := rep ⁻¹' Iio (1/4)

theorem window_measurable : MeasurableSet window := measurableSet_Iio.preimage measurable_rep

theorem wrap : MeasurePreserving ((↑) : ℝ → Circle₁)
    (volume.restrict (Ico start (start+1))) volume := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact AddCircle.measurePreserving_mk 1 start

theorem wrap_window : MeasurePreserving ((↑) : ℝ → Circle₁)
    (volume.restrict (Ico start (1/4))) (volume.restrict window) := by
  have h := wrap.restrict_preimage window_measurable
  rw [Measure.restrict_restrict (window_measurable.preimage wrap.measurable)] at h
  have e : ((↑) : ℝ → Circle₁) ⁻¹' window ∩ Ico start (start+1) = Ico start (1/4) := by
    ext x
    change rep (↑x) < 1/4 ∧ x ∈ Ico start (start+1) ↔ _
    constructor
    · rintro ⟨m,k⟩
      rw [rep_mk k] at m
      exact ⟨k.1,m⟩
    · intro k
      have h : x ∈ Ico start (start+1) := ⟨k.1,k.2.trans (by norm_num [start])⟩
      rw [rep_mk h]
      exact ⟨k.2,h⟩
  rwa [e] at h

theorem window_volume : volume window = ENNReal.ofReal (1/2) := by
  have h := wrap_window.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Real.volume_Ico] at h
  norm_num [start] at h ⊢
  exact h.symm

def profile (x : ℝ) := 1 + 1/2 * cos (2*π*x)

theorem profile_pos (x : ℝ) : 0 < profile x := by
  unfold profile
  linarith [neg_one_le_cos (2*π*x)]

@[fun_prop] theorem profile_continuous : Continuous profile := by unfold profile; fun_prop

def density (x : Circle₁) := profile (rep x)

theorem density_pos (x : Circle₁) : 0 < density x := profile_pos _

theorem density_measurable : Measurable density :=
  profile_continuous.measurable.comp measurable_rep

theorem profile_integral (b : ℝ) :
    (∫ x in start..b, profile x) = b + 1/4 + (sin (2*π*b)+1)/(4*π) := by
  unfold profile start
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left cos (by positivity), integral_cos,
    show 2*π*(-1/4) = -(π/2) by ring, sin_neg, sin_pi_div_two, smul_eq_mul, smul_eq_mul]
  ring
theorem boundary_integral {b : ℝ} (hb : start ≤ b) (hu : b ≤ start + 1)
    {μ : Measure Circle₁} (h : MeasurePreserving ((↑) : ℝ → Circle₁)
      (volume.restrict (Ico start b)) μ) :
    (∫⁻ x, ENNReal.ofReal (density x) ∂μ) =
      ENNReal.ofReal (b + 1/4 + (sin (2*π*b)+1)/(4*π)) := by
  rw [← h.lintegral_comp density_measurable.ennreal_ofReal, ← profile_integral b,
    intervalIntegral.integral_of_le hb, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal
      (profile_continuous.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (Eventually.of_forall fun x => (profile_pos x).le)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [density, rep_mk ⟨hx.1, hx.2.trans_le hu⟩]

/-- Sampling the first coordinate is independent of every other coordinate
and never tests a realized count or a cell volume. -/
def boundary : Measure Circle₁ := volume.withDensity (fun x => ENNReal.ofReal (density x))

instance boundary_probability : IsProbabilityMeasure boundary := by
  constructor
  rw [boundary, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    boundary_integral (by linarith : start ≤ start+1) le_rfl wrap,
    show 2*π*(start+1) = -(π/2) + 2*π by unfold start; ring,
    sin_add_two_pi, sin_neg, sin_pi_div_two]
  norm_num [start]

def bias : ℝ := 1/2 + 1/(2*π)

theorem boundary_window : boundary window = ENNReal.ofReal bias := by
  rw [boundary, withDensity_apply _ window_measurable, boundary_integral
    (by norm_num [start] : start ≤ 1/4) (by norm_num [start]) wrap_window,
    show 2*π*(1/4) = π/2 by ring, sin_pi_div_two]
  unfold bias
  congr 1
  ring

theorem bias_gt : 1/2 < bias := lt_add_of_pos_right _ (by positivity)


end
end Theory.TestGas
