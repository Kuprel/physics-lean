import FromAxioms.GraphLogarithm
import FromAxioms.SpectralPhases

/-!
# Relative modular powers from the bounded transform

Use the frequency log((1-c)/c), where c is the spectral coordinate of
the graph compression. At c=0 or 1 the unitary extension acts as the
identity. Neither endpoint contributes to the state amplitude.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {M : Algebra H} {r : Param}

namespace ModularSpectrum

def damped (d t : ℝ) : ℝ :=
  (t*(1-t)/(t*(1-t)+d)) * Real.log ((1-t+d)/(t+d))

theorem cutoff_limit {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    Tendsto (fun d => damped d t) (𝓝 (0:ℝ)) (𝓝 (Real.log ((1-t)/t))) := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,damped]
  rcases ht.2.eq_or_lt with e|e
  · simp [e,damped]
  have a := sub_pos.mpr e
  have c : ContinuousAt (fun d => damped d t) 0 := by
    unfold damped
    fun_prop (disch := positivity)
  simpa only [damped,add_zero,div_self (mul_pos h a).ne',one_mul] using c.tendsto

def regularized (M : Algebra H) (a x : H) (d : Param) : C(Space M a x,ℝ) := by
  have p (z : Space M a x) : 0 < value z + (d:ℝ) :=
    add_pos_of_nonneg_of_pos (bounds z).1 d.property
  have q (z : Space M a x) : 0 < 1-value z+(d:ℝ) :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (bounds z).2) d.property
  have r (z : Space M a x) : 0 < value z*(1-value z)+(d:ℝ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (bounds z).1
      (sub_nonneg.mpr (bounds z).2)) d.property
  let c := cont_value M a x
  refine ⟨fun z => damped d (value z),?_⟩
  exact ((c.mul (continuous_const.sub c)).div
      ((c.mul (continuous_const.sub c)).add continuous_const) fun z => (r z).ne').mul
    ((((continuous_const.sub c).add continuous_const).div (c.add continuous_const)
      fun z => (p z).ne').log fun z => (div_pos (q z) (p z)).ne')

def frequency (M : Algebra H) (a x : H) : SpectralPhases.Frequency (Space M a x) := by
  let d : ℕ → Param := fun n => ⟨(level n : ℝ)⁻¹,show 0 < (level n:ℝ)⁻¹ from inv_pos.mpr (level n).property⟩
  exact ⟨logValue,fun n => regularized M a x (d n),
    fun z => (cutoff_limit (bounds z)).comp (tendsto_inv_atTop_zero.comp levels)⟩

def powers (M : Algebra H) (a x : H) : Stone.Flow H :=
  SpectralPhases.flow (calcOp M a x) (frequency M a x)

theorem characteristic (M : Algebra H) (a x : H) (t : ℝ) :
    amp ((powers M a x).U t) x =
      ∫ p, SpectralPhases.wave p t ∂distribution M a x := by
  have c : Continuous (fun p => SpectralPhases.wave p t) := by
    unfold SpectralPhases.wave;fun_prop
  rw [distribution,integral_map (measurable_logValue M a x).aemeasurable
    c.aestronglyMeasurable]
  exact SpectralPhases.amplitude (calcOp M a x) (frequency M a x) x t

theorem parts {ν : Measure ℝ} [IsFiniteMeasure ν] {z : ℂ} {t : ℝ}
    (e : z = ∫ p, SpectralPhases.wave p t ∂ν) :
    z.re = (∫ p, Real.cos (p*t) ∂ν) ∧ z.im = ∫ p, Real.sin (p*t) ∂ν := by
  have c : Continuous (fun p => SpectralPhases.wave p t) := by
    unfold SpectralPhases.wave;fun_prop
  have i : Integrable (fun p => SpectralPhases.wave p t) ν :=
    (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
      (ae_of_all _ fun _ => (SpectralPhases.modulus _ _).le)
  rw [e]
  constructor
  · refine (integral_re i).symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
    change (SpectralPhases.wave p t).re = _
    simp [SpectralPhases.wave,Complex.exp_re]
  refine (integral_im i).symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  change (SpectralPhases.wave p t).im = _
  simp [SpectralPhases.wave,Complex.exp_im]

def spectralLaw {N : VonNeumannAlgebra H} (cyc : Cyclic N.toStarSubalgebra a)
    (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    {U : ℝ → UnitaryOp H} (h : ∀ s, U s x = (powers N.toStarSubalgebra a x).U s x) :
    SpectralLaw N a x U where
  ν := distribution N.toStarSubalgebra a x
  finite := inferInstance
  form := moment cyc ha hx
  resolvent := representation cyc ha hx
  re s := by
    rw [amp,h]
    exact (parts (characteristic _ a x s)).1
  im s := by
    rw [amp,h]
    exact (parts (characteristic _ a x s)).2

end ModularSpectrum

end
end FromAxioms.RelativeGraph
