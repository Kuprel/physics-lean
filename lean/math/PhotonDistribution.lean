import math.PhotonSpectrum
import math.GaussianParticles

/-!
# Momentum distribution of a single photon

For a real test acting once on the vacuum the momentum law is the
sum of the two pushforwards of squared helicity amplitudes. The
measure retains the squared norm of the vector as its total mass.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open Filter MeasureTheory SpinFrame WightmanDomain TranslationAlgebra
  SpectralCharacters GaussianParticles
open scoped ComplexConjugate InnerProductSpace ENNReal

def intensity (f : Test) (b : Bool) (p : Point) :=
  ENNReal.ofReal (‖amplitude f b 1 p‖ ^ 2)

theorem measurable_intensity (f : Test) (b : Bool) : Measurable (intensity f b) :=
  ENNReal.measurable_ofReal.comp (((amplitude_continuous f b).norm.measurable).pow_const 2)

def component (f : Test) (b : Bool) :=
  (MaxwellPackets.μ.withDensity (intensity f b)).map cone

instance finite_component (f : Test) (b : Bool) : IsFiniteMeasure (component f b) := by
  have i := (memLp_two_iff_integrable_sq_norm (amplitude_mem f b).aestronglyMeasurable).mp (amplitude_mem f b)
  let _ : IsFiniteMeasure (MaxwellPackets.μ.withDensity (intensity f b)) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      i.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)).mpr i)
  unfold component
  infer_instance

theorem component_transform (L : Parameter) (f : Test) (b : Bool) :
    charFunDual (component f b) L = ⟪launch f b,launch (testAction (shifts (.ofAdd L)) f) b⟫_ℂ := by
  rw [spectral,charFunDual_apply,component,integral_map cone_continuous.measurable.aemeasurable
    (show Continuous (fun v => Complex.exp (↑(L v) * Complex.I)) from
      continuous_e L).aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
      (measurable_intensity f b) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  rw [intensity,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,
    density,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rfl

def single (f : realTests) := space.j (ket [f])

theorem single_orthogonal (f : realTests) : ⟪(Ω space).val,single f⟫_ℂ = 0 :=
  GaussianParticles.orthogonal ψ space f

theorem single_transform (f : realTests) (L : Parameter) :
    charFunDual (JointMomentum.law evolution (single f)) L =
      ⟪ψ f,ψ (Multiplicative.ofAdd L • f)⟫_ℂ := by
  rw [JointMomentum.characteristic,show evolution.U L = translation.U (.ofAdd L) from rfl,
    single,translation.coefficient]
  change (gaussian ψ).W [f,Multiplicative.ofAdd L • f] = _
  rw [gaussian_wick,FreeField.wick_two]

theorem single_law (f : realTests) :
    JointMomentum.law evolution (single f) = component f true + component f false := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [single_transform,sum_transform,component_transform,component_transform]
  change ⟪ψ f,ψ (SpinPoincare.projection (shifts (.ofAdd L)) • f)⟫_ℂ = _
  rw [lift_test,PiLp.inner_apply,Fintype.sum_bool]
  rfl

end
end Theory.MaxwellReadings.Radiation
