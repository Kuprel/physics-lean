import math.ResolventLog
import math.YukawaLayers

/-!
# Logarithmic momentum exchange as a resolvent integral

The subtraction at unit frequency is a contact term. The spectral
parameter is the square of an inverse length in cycles per unit length.
-/
namespace Theory.LogarithmicPole
noncomputable section
open Real Set MeasureTheory FourierTransform QEDCoulomb
open scoped SchwartzMap

def layer (s : ℝ) (k : Space) := 1/(1+s) - 1/(‖k‖^2+s)

theorem layers {k : Space} (hk : k ≠ 0) :
    IntegrableOn (fun s => layer s k) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), layer s k) = log (‖k‖^2) ∧
    (∫ s in Ioi (0:ℝ), ‖layer s k‖) = ‖log (‖k‖^2)‖ := by
  have e := RelativeGraph.gap_log (log (‖k‖^2))
  rw [RelativeGraph.spectralMeasure,
    integral_subtype_comap measurableSet_Ioi (RelativeGraph.gap _),
    integral_subtype_comap measurableSet_Ioi (fun s => ‖RelativeGraph.gap (log (‖k‖^2)) s‖)]
    at e
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr ?_,?_⟩
  · simpa only [Function.comp_def,RelativeGraph.gap,exp_log (by positivity : 0 < ‖k‖^2),layer]
      using! e.1
  · simpa only [RelativeGraph.gap,exp_log (by positivity : 0 < ‖k‖^2),layer] using e.2

theorem test_integrable (φ : 𝓢(Space, ℂ)) :
    Integrable (fun k => ‖log (‖k‖^2)‖*‖φ k‖) := by
  refine ((φ.integrable_pow_mul volume 2).add
    (inverse_power_integrable φ 2 (by decide))).mono' (by
      apply Measurable.aestronglyMeasurable
      fun_prop) ?_
  have h0 : ∀ᵐ k : Space, k ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with k hk
  rw [Real.norm_of_nonneg (by positivity),Pi.add_apply,← add_mul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : 0 < ‖k‖^2 := by positivity
  have hi := inv_pos.mpr h
  have he := log_le_sub_one_of_pos hi
  rw [log_inv] at he
  exact abs_le.mpr ⟨by linarith, by linarith [log_le_sub_one_of_pos h]⟩

theorem spectral (φ : 𝓢(Space, ℂ)) :
    (∫ k, log (‖k‖^2) • φ k) = ∫ s in Ioi (0:ℝ), ∫ k, layer s k • φ k := by
  have h0 : ∀ᵐ k : Space, k ≠ 0 := by simp [ae_iff]
  have m : Measurable (Function.uncurry (fun s k => layer s k • φ k)) := by
    unfold Function.uncurry layer
    fun_prop
  have hp : Integrable (Function.uncurry (fun s k => layer s k • φ k))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [h0] with k hk
      exact (layers hk).1.smul_const (φ k)
    · refine (test_integrable φ).congr ?_
      filter_upwards [h0] with k hk
      simp only [Function.uncurry_apply_pair,norm_smul]
      rw [integral_mul_const,(layers hk).2.2]
  rw [integral_integral_swap hp]
  refine integral_congr_ae ?_
  filter_upwards [h0] with k hk
  rw [integral_smul_const,(layers hk).2.1]

theorem at_origin (φ : 𝓢(Space, ℂ)) : (∫ k, (𝓕 φ) k) = φ 0 := by
  have h := congrArg (fun f : 𝓢(Space, ℂ) => f 0)
    (fourierInv_fourier_eq (F := 𝓢(Space, ℂ)) φ)
  change (𝓕⁻ (𝓕 φ)) 0 = _ at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
  simpa using h

def screened (s : ℝ) (x : Space) := π * YukawaLayers.tail (√s) x

theorem one_layer (φ : 𝓢(Space, ℂ)) (h : φ 0 = 0) {s : ℝ} (hs : 0 < s) :
    (∫ k, layer s k • (𝓕 φ) k) = -(∫ x, screened s x • φ x) := by
  have hi : Integrable (fun k => YukawaLayers.pole (√s) k • (𝓕 φ) k) := by
    refine (YukawaLayers.compare_pole (√s) (𝓕 φ)).mono' (by
      unfold YukawaLayers.pole; fun_prop) ?_
    filter_upwards with k
    rw [norm_smul,Real.norm_of_nonneg (by unfold YukawaLayers.pole; positivity)]
  have e (k : Space) : layer s k = 1/(1+s) - π * YukawaLayers.pole (√s) k := by
    rw [layer,YukawaLayers.pole,sq_sqrt hs.le,mul_inv]
    field_simp
  simp only [e,sub_smul,screened,mul_smul]
  have ia : Integrable (fun k : Space => (1/(1+s)) • (𝓕 φ) k) :=
    (𝓕 φ).integrable.smul (1/(1+s))
  have ib : Integrable (fun k : Space => π • YukawaLayers.pole (√s) k • (𝓕 φ) k) :=
    hi.smul π
  rw [integral_sub ia ib,
    integral_smul,at_origin,h,smul_zero,zero_sub,integral_smul,integral_smul,
    YukawaLayers.transform (sqrt_nonneg s)]

end
end Theory.LogarithmicPole
