import math.PhotonAxis
import math.ConeSpectrum
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Decay along every nonconstant spacetime line

Rotate the spatial component onto the third axis. With the massless
cone chart the phase is then linear in the two radial coordinates.
At least one coefficient is nonzero, even for a null translation.
The Riemann–Lebesgue lemma applies to the chart integral.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open MeasureTheory SpinFrame Matrix Wigner Filter Topology TranslationAlgebra
  ScalarField LightKernel MomentumSpectrum
open scoped Real FourierTransform

private def frequencyLine (x : Four) : StrongDual ℝ Point :=
  LinearMap.toContinuousLinearMap {
    toFun p := (-(p.1.1+p.1.2)*x 0 + (p.1.1-p.1.2)*radius x) / (2*π)
    map_add' := by intro p q; simp only [Prod.fst_add,Prod.snd_add]; ring
    map_smul' := by
      intro a p
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
      ring }

private theorem projected (x : Four) (p : Point) :
    (2*π) * frequencyLine x p = cone p ⬝ᵥ (Gauge.metric *ᵥ LightKernel.axis x) := by
  rw [paired_axis]
  change 2*π*((-(p.1.1+p.1.2)*x 0 + (p.1.1-p.1.2)*radius x) / (2*π)) = _
  field_simp

private theorem nonzero {L : Parameter} (hL : L ≠ 0) :
    frequencyLine (displacement L) ≠ 0 := by
  let x := displacement L
  intro h
  have test (p : Point) :
      -(p.1.1+p.1.2)*x 0 + (p.1.1-p.1.2)*radius x = 0 := by
    rw [← paired_axis,← projected,show frequencyLine x = 0 from h]
    simp
  have a := test ((1,0),0)
  have b := test ((0,1),0)
  norm_num at a b
  have hz : LightKernel.axis x = 0 := by
    have u : x 0 = 0 := by linarith
    have v : radius x = 0 := by linarith
    ext i
    fin_cases i <;> simp [LightKernel.axis,u,v]
  obtain ⟨R,_,e⟩ := align x
  rw [hz,mulVec_zero] at e
  exact hL (ContinuousLinearMap.ext fun p => by
    rw [← SharpMass.pair,show displacement L = 0 from e.symm,mulVec_zero,dotProduct_zero]
    rfl)

private theorem escape {L : Parameter} (hL : L ≠ 0) :
    Tendsto (fun t : ℝ => t • frequencyLine (displacement L)) atTop
      (cocompact (StrongDual ℝ Point)) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_smul]
  exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr (nonzero hL))

theorem oscillatory (g : Four → ℂ) {L : Parameter} (hL : L ≠ 0) :
    Tendsto (fun t : ℝ => ∫ p, g (cone p) * ConeSpectrum.mode (cone p) ((-t) • L)
      ∂MaxwellPackets.μ) atTop (𝓝 0) := by
  let x := displacement L
  obtain ⟨R,_,e⟩ := align x
  let f (p : Point) := g (toMatrix R *ᵥ cone p)
  let _ := point_haar
  have h := (tendsto_integral_exp_smul_cocompact (chart.indicator f) volume).comp (escape hL)
  apply h.congr'
  filter_upwards with t
  rw [Function.comp_apply,← PhotonCone.invariant_frame R
    (fun q => g q * ConeSpectrum.mode q ((-t) • L)),chart_measure,← integral_indicator
      (show MeasurableSet chart from (measurableSet_Ioi.prod measurableSet_Ioi).prod measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ chart
  · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,Circle.smul_def,smul_eq_mul,
      Real.fourierChar_apply,ConeSpectrum.mode,_root_.smul_apply,
      _root_.smul_apply,smul_eq_mul,smul_eq_mul,
      ← SharpMass.pair,show displacement L = x from rfl,transported R x e,← projected,mul_comm _ (f p)]
    have eq : 2*π * -(t * frequencyLine x p) = -t * (2*π * frequencyLine x p) := by ring
    rw [eq]
  · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,smul_zero]

end
end Theory.MaxwellReadings.Radiation
