import FromAxioms.LightFrontScale
import FromAxioms.LightFrontBoost

/-!
# Scalar Fourier transform with angular frequencies

The transform sends real position wave functions to wave functions
invariant under conjugation and momentum reversal. We check the
normalization and the intertwining on Schwartz functions and pass to
the full one-dimensional Hilbert space.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open scoped SchwartzMap FourierTransform

def factor : ℝ := (2*π)⁻¹

theorem factor_pos : 0 < factor := by unfold factor; positivity

def angular : Waves ℝ ≃ₗᵢ[ℂ] Waves ℝ :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans (dilation factor_pos)

theorem angular_ae (f : 𝓢(ℝ,ℂ)) :
    ⇑(angular (f.toLp 2)) =ᵐ[volume]
      fun k => (Real.sqrt factor:ℂ) * ∫ y : ℝ, unit (-y*k) * f y := by
  have h : Lp.fourierTransformₗᵢ ℝ ℂ (f.toLp 2 volume) = (𝓕 f).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq f
  rw [angular,LinearIsometryEquiv.trans_apply,h]
  filter_upwards [dilation_ae factor_pos ((𝓕 f).toLp 2),
    (dilation_preserves factor_pos).ae ((𝓕 f).coeFn_toLp 2 volume)] with k a b
  rw [a,b,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : -2 * π * y * (factor * k) = -y*k := by
    unfold factor
    field_simp [Real.pi_ne_zero]
  simp only [e,unit,smul_eq_mul]

def parity : Waves ℝ →ₗᵢ[ℂ] Waves ℝ :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

theorem parity_ae (x : Waves ℝ) : ⇑(parity x) =ᵐ[volume] fun t => x (-t) :=
  Lp.coeFn_compMeasurePreserving _ (Measure.measurePreserving_neg volume)

theorem angular_real (x : Waves ℝ) : star (parity (angular x)) = angular (star x) := by
  have d : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  refine d.induction_on x ?_ (fun f => ?_)
  · exact isClosed_eq (star_cont.comp (parity.continuous.comp angular.continuous))
      (angular.continuous.comp star_cont)
  let g := f.postcompCLM conjCLE.toContinuousLinearMap
  have h : star (f.toLp 2 volume) = g.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [star_ae (f.toLp 2 volume),f.coeFn_toLp 2 volume,g.coeFn_toLp 2 volume]
      with t a b c
    rw [a,b,c]
    rfl
  rw [SchwartzMap.toLpCLM_apply,h]
  apply Lp.ext
  filter_upwards [star_ae (parity (angular (f.toLp 2))),parity_ae (angular (f.toLp 2)),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (angular_ae f),
    angular_ae g] with k a b c e
  rw [a,b,c,e,map_mul,conj_ofReal,← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change conj (unit (-y * -k) * f y) = unit (-y*k) * conj (f y)
  simp [unit,← exp_conj]

end
end FromAxioms.LightFront
