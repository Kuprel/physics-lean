import math.ConeSpectrum

/-!
# Superposition of forward characters

An absolutely integrable complex two-point weight need not be
nonnegative. Only its momentum map needs to be future directed.
-/
namespace Theory.ConeSpectrum
noncomputable section
open MeasureTheory SpinFrame Electrodynamics TranslationAlgebra WordReadings

theorem superposition {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {p : X → Four} (hp : Continuous p) (forward : ∀ᵐ z ∂μ, Future (p z))
    {g : X → ℂ} (hg : Integrable g μ) :
    Supported (fun L => ∫ z, g z * mode (p z) L ∂μ) := by
  have c (L : Parameter) : Continuous (fun z => mode (p z) L) :=
    mode_continuous.comp (hp.prodMk continuous_const)
  refine ⟨?_,⟨∫ z, ‖g z‖ ∂μ,integral_nonneg fun z => norm_nonneg _,?_⟩,?_⟩
  · refine continuous_of_dominated (bound := fun z => ‖g z‖)
      (fun L => hg.1.mul (c L).aestronglyMeasurable) ?_ hg.norm ?_
    · exact fun L => ae_of_all _ fun z => by simp only [norm_mul,mode_norm,mul_one,le_refl]
    · filter_upwards with z
      exact continuous_const.mul (mode_continuous.comp
        ((continuous_const (y := p z)).prodMk (continuous_id (X := Parameter))))
  · intro L
    simpa only [norm_mul,mode_norm,mul_one] using
      norm_integral_le_integral_norm (μ := μ) (fun z => g z * mode (p z) L)
  · intro u hu vanish
    have joint : Continuous (fun t : V × X => wave (p t.2) t.1) := by
      simp only [wave,mode,phase_apply]
      fun_prop
    have hi : Integrable (fun t : V × X => u t.1 * (g t.2 * wave (p t.2) t.1))
        (volume.prod μ) := by
      refine (hu.norm.mul_prod hg.norm).mono'
        (hu.1.comp_fst.mul (hg.1.comp_snd.mul joint.aestronglyMeasurable)) ?_
      exact ae_of_all _ fun t => by simp only [norm_mul,norm,mul_one,le_refl]
    simp_rw [← integral_const_mul]
    change (∫ x, ∫ z, u x * (g z * wave (p z) x) ∂μ) = 0
    rw [integral_integral_swap (f := fun x z => u x * (g z * wave (p z) x)) hi]
    apply integral_eq_zero_of_ae
    filter_upwards [forward] with z hz
    simp_rw [mul_left_comm (u _) (g z)]
    rw [integral_const_mul,vanish _ hz,mul_zero]
    rfl

end
end Theory.ConeSpectrum
