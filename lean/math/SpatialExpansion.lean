import math.ResponseExpansion
import math.SpatialScattering

/-!
# Spatial source coefficients

Equality along arbitrarily small complex rescalings of a given test
determines every coefficient for that test. With stationary vacua
the first coefficient is exactly the smearing of the one-point field.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open SchrodingerMath.Series ScatteringResponse MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

variable {X H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def scale (J : Source X) (z : ℂ) : Source X :=
  ⟨fun q => z * J.val q, contDiff_const.mul J.property.1, J.property.2.mul_left⟩

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} (F : Stone.Flow H) (G : Stone.Flow K)
    (v : H) (w : K) {J : Source X} {R : ℝ}

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem smear_scale (J : Source X) (z : ℂ) (A : X → H →L[ℂ] H) :
    smear (scale J z) A = z • smear J A := by
  funext t
  simp only [smear, scale, mul_smul, integral_smul, Pi.smul_apply]

theorem expansion (ha : Continuous A) (h : Covers J R) :
    HasFPowerSeriesOnBall (fun z => functional F A v (scale J z))
      (FormalMultilinearSeries.ofScalars ℂ (coefficient F (smear J A) v R)) 0 ∞ := by
  simp only [functional, smear_scale]
  exact response_series F (smear_regular J ha) (smear_off J A h) v

theorem read_coefficients (ha : Continuous A) (hb : Continuous B) (h : Covers J R)
    (e : ∀ᶠ z in 𝓝 (0:ℂ), functional F A v (scale J z) = functional G B w (scale J z)) :
    coefficient F (smear J A) v R = coefficient G (smear J B) w R :=
  FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((expansion F v ha h).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      (expansion G w hb h).hasFPowerSeriesAt e)

def mean (A : X → H →L[ℂ] H) (v : H) (x : X) := ⟪v,A x v⟫_ℂ

omit [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
  [CompleteSpace H] in
theorem mean_cont (ha : Continuous A) : Continuous (mean A v) :=
  continuous_const.inner (ha.clm_apply continuous_const)

theorem mean_smear (ha : Continuous A) (t : ℝ) :
    ⟪v,smear J A t v⟫_ℂ = smear J (mean A v) t := by
  have h := (ContinuousLinearMap.apply ℂ H v).integrable_comp (smear_int J ha t)
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at h
  rw [smear_apply J ha, ← integral_inner h]
  simp only [smear, mean, inner_smul_right, smul_eq_mul]

theorem first (ha : Continuous A) (hx : ∀ t, F.U t v = v) (hr : 0 < R) (h : Covers J R) :
    coefficient F (smear J A) v R 1 = -Complex.I * ∫ t, smear J (mean A v) t := by
  have hc := regular F _ (smear_regular J ha) v
  have hi := (hc.intervalIntegrable (μ := volume) (-R) R).1
  have he (t : ℝ) : ⟪v,pulse F (smear J A) t v⟫_ℂ = -Complex.I * smear J (mean A v) t := by
    rw [pulse_apply, hx, inner_smul_right, Stone.move, hx, mean_smear v ha]
  simp only [coefficient, term]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_inner hi]
  simp_rw [he, integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  exact smear_off J _ h t (le_of_not_gt fun hp => ht ⟨(abs_lt.mp hp).1,(abs_lt.mp hp).2.le⟩)

end
end Theory.SpatialSource
