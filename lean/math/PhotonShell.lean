import math.PhotonFourier

/-!
# Square-integrable Maxwell amplitudes

The spinor square costs at most two times the energy. Four powers
of Schwartz decay leave an integrable majorant for the squared
amplitude, also at the cone tip. No infrared or ultraviolet cutoff
is needed. The restriction is made simultaneously for both helicities.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory Set SpinFrame SpinPoincare MaxwellModes Matrix PhotonField
open scoped SchwartzMap Real

def chart : Set Point := (Ioi 0 ×ˢ Ioi 0) ×ˢ Ioo 0 1

theorem chart_measure : MaxwellPackets.μ = volume.restrict chart := by
  unfold MaxwellPackets.μ VacuumModes.quadrant MaxwellPackets.angleMeasure SpinorPackets.angleMeasure
  rw [Measure.prod_restrict,Measure.prod_restrict,← Measure.volume_eq_prod,← Measure.volume_eq_prod]
  rfl

theorem chart_ae : ∀ᵐ p ∂MaxwellPackets.μ, p ∈ chart := by
  rw [chart_measure]
  exact ae_restrict_mem ((measurableSet_Ioi.prod measurableSet_Ioi).prod measurableSet_Ioo)

theorem cone_energy (p : Point) : cone p 0 = p.1.1 + p.1.2 := rfl

theorem cone_bound {p : Point} (hp : p ∈ chart) :
    1 + ‖p‖ ≤ 2 * π * (1 + ‖frequency (cone p)‖) := by
  have a : 0 < p.1.1 := hp.1.1
  have b : 0 < p.1.2 := hp.1.2
  have scale : p.1.1 + p.1.2 ≤ 2 * π * ‖frequency (cone p)‖ := by
    have h := PiLp.norm_apply_le (frequency (cone p)) 0
    have e : (frequency (cone p)).ofLp 0 = (p.1.1 + p.1.2) / (2 * π) := by
      simp [frequency,coordinate,Gauge.metric,Matrix.vecHead,cone_energy]
      ring
    rw [e,Real.norm_of_nonneg (by positivity)] at h
    exact (div_le_iff₀' (by positivity : 0 < 2 * π)).mp h
  rw [Prod.norm_def,Prod.norm_def,Real.norm_of_nonneg a.le,Real.norm_of_nonneg b.le,
    Real.norm_of_nonneg hp.2.1.le]
  rw [← le_sub_iff_add_le']
  exact max_le (max_le (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]))
    (by linarith [hp.2.2,Real.pi_gt_three])

theorem sheet_continuous (b : Bool) (i : Fin 2) : Continuous fun p => sheet b p i := by
  cases b <;> fin_cases i <;> simp [sheet,PhotonPolarization.spinor,PhotonMoments.harmonic] <;>
    fun_prop

theorem sheet_sq (b : Bool) (i : Fin 2) {p : Point} (hp : p ∈ chart) :
    ‖sheet b p i‖^2 ≤ 2 * (p.1.1+p.1.2) := by
  have a : 0 < p.1.1 := hp.1.1
  have c : 0 < p.1.2 := hp.1.2
  have unit : ‖PhotonMoments.harmonic 1 p.2‖ = 1 := by
    simp [PhotonMoments.harmonic,Complex.norm_exp]
  cases b <;> fin_cases i <;>
    simp [sheet,PhotonPolarization.spinor,unit,mul_pow,Real.sq_sqrt a.le,
      Real.sq_sqrt c.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> linarith

theorem strength_bound (b : Bool) (i j : Fin 2) {p : Point} (hp : p ∈ chart) :
    ‖strength (sheet b p) i j‖ ≤ 4 * (1+‖p‖) := by
  rw [strength,vecMulVec_apply,norm_mul]
  have a : p.1.1 ≤ ‖p‖ := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have c : p.1.2 ≤ ‖p‖ := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  nlinarith [sheet_sq b i hp,sheet_sq b j hp,sq_nonneg (‖sheet b p i‖ - ‖sheet b p j‖)]

def size (f : 𝓢(Four, ℂ)) :=
  2^4 * (Finset.Iic (4,0)).sup (schwartzSeminormFamily ℂ Space ℂ) (spectrum f)

theorem restriction_estimate (f : 𝓢(Four, ℂ)) {p : Point} (hp : p ∈ chart) :
    (1 + ‖p‖)^4 * ‖symbol f (cone p)‖ ≤ (2*π)^4 * size f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (4,0))
    (k := 4) (n := 0) le_rfl le_rfl (spectrum f) (frequency (cone p))
  rw [norm_iteratedFDeriv_zero] at h
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (cone_bound hp) 4) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def weight (p : Point) : ℝ := ((1 + ‖p‖)^3)⁻¹

theorem point_haar : (volume : Measure Point).IsAddHaarMeasure := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (ℝ × ℝ)) volume

theorem weight_mem : MemLp weight 2 MaxwellPackets.μ := by
  rw [chart_measure,memLp_two_iff_integrable_sq_norm
    (show Continuous weight by unfold weight; fun_prop (disch := intro x; positivity)).aestronglyMeasurable]
  let _ := point_haar
  have h : Integrable (fun p : Point => (1 + ‖p‖) ^ (-(6 : ℝ))) volume :=
    integrable_one_add_norm (μ := volume (α := Point))
      (by norm_num [Point,MaxwellPackets.Point])
  refine h.restrict.congr (ae_of_all _ fun p => ?_)
  change (1 + ‖p‖) ^ (-(6 : ℝ)) = ‖weight p‖ ^ 2
  rw [weight,Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity)]
  norm_cast
  rw [inv_pow,← pow_mul]

theorem component_continuous (f : 𝓢(Four, ℂ)) (b : Bool) (i j : Fin 2) :
    Continuous (fun p => symbol f (cone p) * strength (sheet b p) i j) :=
    ((spectrum f).continuous.comp (frequency_continuous.comp cone_continuous)).mul
      ((sheet_continuous b i).mul (sheet_continuous b j))

theorem component_mem (f : 𝓢(Four, ℂ)) (b : Bool) (i j : Fin 2) :
    MemLp (fun p => symbol f (cone p) * strength (sheet b p) i j) 2 MaxwellPackets.μ := by
  have m := component_continuous f b i j
  refine weight_mem.of_le_mul (c := 4 * ((2*π)^4 * size f)) m.aestronglyMeasurable ?_
  filter_upwards [chart_ae] with p hp
  rw [norm_mul,weight,Real.norm_of_nonneg (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strength_bound b i j hp) (norm_nonneg _))
    (by positivity : 0 ≤ (1 + ‖p‖)^3)).trans ?_
  linarith only [restriction_estimate f hp]

theorem amplitude_terms (f : Test) (b : Bool) :
    amplitude f b 1 = fun p => ∑ i, ∑ j,
      symbol (f b i j) (cone p) * strength (sheet b p) j i := by
  funext p
  simp [amplitude,shell_matrix,testMatrix,trace,Matrix.mul_apply]

theorem amplitude_continuous (f : Test) (b : Bool) : Continuous (amplitude f b 1) := by
  rw [amplitude_terms]
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => component_continuous (f b i j) b j i

theorem amplitude_mem (f : Test) (b : Bool) :
    MemLp (amplitude f b 1) 2 MaxwellPackets.μ := by
  rw [amplitude_terms]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => component_mem (f b i j) b j i

end
end Theory.MaxwellReadings
