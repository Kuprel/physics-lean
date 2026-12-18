import math.SwitchedDetector
import math.DetectorSpectrum

/-! # From the two vacuum-mode integrals to the switched spectrum -/
namespace Theory.DetectorSpectrum
open MeasureTheory Set Real VacuumModes ThermalDensity SwitchedDetector
open scoped FourierTransform
noncomputable section

theorem integrate {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ v, f (energy v) ∂quadrant) = ∫ w in Ioi (0:ℝ), w * f w := by
  rw [← integral_map (by unfold energy; fun_prop : AEMeasurable energy quadrant)
    hf.aestronglyMeasurable, modes,
    integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : 0 < w
  · simp [hw,ENNReal.toReal_ofReal hw.le]
  · simp [hw,ENNReal.ofReal_of_nonpos (le_of_not_gt hw)]

theorem inertial_pair {p : ℝ → ℝ} (hp : Measurable p) :
    (∫ v, p (-energy v) ∂quadrant) = ∫ w, p w * inertial w := by
  rw [integrate (f := fun w => p (-w)) (hp.comp measurable_neg),
    ← integral_neg_eq_self (fun w => p w * inertial w),← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : 0 < w
  · simp [hw,inertial,max_eq_left hw.le,mul_comm]
  · simp [hw,inertial,max_eq_right (le_of_not_gt hw)]

theorem weight (β ε : ℝ) {p : ℝ → ℝ} (hp : Measurable p) :
    (∫ v, p (energy v) * density β ε v ∂quadrant) =
      ∫ w in Ioi (0:ℝ), p w * (w * density β ε (w,0)) := by
  let g := fun w => p w * (exp (-ε*w) / (1-exp (-β*w)))
  have h : Measurable g := by unfold g; fun_prop
  rw [show (fun v => p (energy v) * density β ε v) = (fun v => g (energy v))
    from rfl,integrate h]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [g,density,boltz,energy,add_zero]
  ring

theorem mode_pair {β : ℝ} (hb : 0 < β) {p : ℝ → ℝ} (hp : Measurable p)
    (hi : Integrable (fun w => p w * thermal β w)) :
    (∫ v, p (-energy v) * density β 0 v ∂quadrant) +
    (∫ v, p (energy v) * density β β v ∂quadrant) = ∫ w, p w * thermal β w := by
  rw [weight β 0 (p := fun w => p (-w)) (hp.comp measurable_neg),weight β β hp]
  have e : (∫ w, p w * thermal β w) =
      (∫ w in Ioi (0:ℝ), p (-w)*thermal β (-w)) +
        ∫ w in Ioi (0:ℝ), p w * thermal β w := by
    rw [integral_comp_neg_Ioi 0 (fun w => p w * thermal β w),neg_zero,
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi.integrableOn hi.integrableOn,Iic_union_Ioi,setIntegral_univ]
  rw [e]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    have h := negative_frequency (v := (w,0)) hb (by simpa [energy] using hw)
    simp only [energy,add_zero] at h
    simp only [h]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    have h := positive_frequency (v := (w,0)) hb (by simpa [energy] using hw)
    simp only [energy,add_zero] at h
    simp only [h]

def gain (χ : Test) (ω T w : ℝ) := ‖𝓕 (fun t : ℝ => χ (t/T)) ((ω-w)/(2*π))‖^2

theorem finite {β T : ℝ} (hb : 0 < β) (ht : 0 < T) (χ : Test) (ω : ℝ) :
    Measurable (gain χ ω T) ∧ Integrable (fun w => gain χ ω T w * thermal β w) := by
  have hg : Measurable (gain χ ω T) := by
    unfold gain
    simp_rw [stretch χ ht]
    fun_prop
  refine ⟨hg,?_⟩
  let k := 2*π/T
  have hk : 0 < k := by unfold k; positivity
  let g := fun x => ‖𝓕 χ x‖^2 * thermal β (ω-k*x)
  have hi : Integrable g := by
    refine (majorant (𝓕 χ) (β⁻¹+‖ω‖) k).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((𝓕 χ).continuous.norm.pow 2).measurable.mul
        ((measurable β).comp (f := fun x => ω-k*x) (by fun_prop))).aestronglyMeasurable
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),add_assoc]
    refine mul_le_mul_of_nonneg_left ((growth hb _).trans
      (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))) (sq_nonneg _)
    rw [norm_mul,Real.norm_of_nonneg hk.le]
  have H := ((hi.comp_mul_left' (inv_ne_zero hk.ne')).comp_sub_left ω).const_mul (T^2)
  refine H.congr (ae_of_all _ fun x => ?_)
  simp only [g,gain,stretch χ ht,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,
    mul_inv_cancel_left₀ hk.ne',sub_sub_cancel]
  rw [show k⁻¹*(ω-x) = T*((ω-x)/(2*π)) by unfold k; field_simp, mul_assoc]

theorem switched {β T : ℝ} (hb : 0 < β) (ht : 0 < T) (χ : Test) (ω : ℝ) :
    (∫ v, gain χ ω T (-energy v) * density β 0 v ∂quadrant) +
    (∫ v, gain χ ω T (energy v) * density β β v ∂quadrant) =
      2*π*T * response χ (thermal β) ω T := by
  obtain ⟨hm,hi⟩ := finite hb ht χ ω
  rw [mode_pair hb hm hi,← integral_sub_left_eq_self _ volume ω]
  let f := fun v => ‖𝓕 (fun t : ℝ => χ (t/T)) v‖^2 * thermal β (ω-2*π*v)
  have e (x : ℝ) : gain χ ω T (ω-x) * thermal β (ω-x) = f ((2*π)⁻¹*x) := by
    simp only [gain,f,sub_sub_cancel,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0),
      div_eq_inv_mul]
  simp_rw [e]
  rw [Measure.integral_comp_inv_mul_left, abs_of_pos (by positivity),smul_eq_mul]
  change _ = 2*π*T * ((∫ v, f v) / T)
  field_simp

end
end Theory.DetectorSpectrum
