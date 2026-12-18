import math.GramSpectrum
import math.PhotonEquations

/-!
# The translation spectrum of photon wave packets

Displacements and momenta are paired with the Lorentz metric. In
dual coordinates a translation multiplies every emitted amplitude by
the character exp(i L(p)). Its momentum is future directed and null.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame SpinPoincare MaxwellModes Matrix MeasureTheory TranslationAlgebra
  ConnectedSpectrum ConeSpectrum
open scoped ComplexConjugate InnerProductSpace

def shifts : Shift →* Lifted where
  toFun a := MomentumSpectrum.translate (MomentumSpectrum.displacement a.toAdd)
  map_one' := Motion.ext (Matrix.mulVec_zero Gauge.metric) rfl
  map_mul' a b := by
    change MomentumSpectrum.translate (MomentumSpectrum.displacement (a.toAdd+b.toAdd)) = _
    rw [show MomentumSpectrum.displacement (a.toAdd+b.toAdd) =
        MomentumSpectrum.displacement a.toAdd + MomentumSpectrum.displacement b.toAdd from
      Matrix.mulVec_add _ _ _]
    exact ProjectivePoincare.trans_add _ _

theorem frequency_shift (L : Parameter) (f : Test) (b : Bool) (p : Point) :
    amplitude (testAction (shifts (.ofAdd L)) f) b 1 p =
      mode (cone p) L * amplitude f b 1 p := by
  let g := shifts (.ofAdd L)
  have x : frameMap g (cone p) = cone p := by
    change spinFrames 1 *ᵥ cone p = _
    rw [map_one,one_mulVec]
  have y : spin g b = 1 := spin_one b
  have e := atSpinor_frame g f b (cone p) (sheet b p)
  rw [x,y,one_mulVec,character,show g.shift = MomentumSpectrum.displacement L from rfl,
    SharpMass.pair] at e
  simpa only [atSpinor,shell_matrix,ConeSpectrum.mode,amplitude,g] using e

def density (f k : Test) (b : Bool) (p : Point) :=
  conj (amplitude f b 1 p) * amplitude k b 1 p

theorem finite (f k : Test) (b : Bool) : Integrable (density f k b) MaxwellPackets.μ :=
  (amplitude_mem f b).star.integrable_mul (amplitude_mem k b)

theorem spectral (L : Parameter) (f k : Test) (b : Bool) :
    ⟪launch f b,launch (testAction (shifts (.ofAdd L)) k) b⟫_ℂ =
      ∫ p, density f k b p * mode (cone p) L ∂MaxwellPackets.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [launch_value f b,launch_value (testAction (shifts (.ofAdd L)) k) b]
    with p h j
  rw [RCLike.inner_apply',h,j,frequency_shift,density]
  ring

theorem future : ∀ᵐ p ∂MaxwellPackets.μ, Electrodynamics.Future (cone p) := by
  filter_upwards [chart_ae] with p hp
  apply (future_interval _).mpr
  refine ⟨?_,?_⟩
  · rw [cone_energy]
    exact add_nonneg (le_of_lt hp.1.1) (le_of_lt hp.1.2)
  · simpa using (Differential.null 1 hp).le

theorem chiral_spectrum (f k : Test) (b : Bool) :
    Supported (fun L => ⟪launch f b,launch (testAction (shifts (.ofAdd L)) k) b⟫_ℂ) := by
  let _ : SFinite MaxwellPackets.μ := by rw [chart_measure]; infer_instance
  simp_rw [spectral]
  exact ConeSpectrum.superposition cone_continuous future (finite f k b)

theorem packet_spectrum (f k : Test) :
    Supported (fun L => ⟪packet f,packet (testAction (shifts (.ofAdd L)) k)⟫_ℂ) := by
  simp_rw [PiLp.inner_apply,Fintype.sum_bool]
  exact (chiral_spectrum f k true).add (chiral_spectrum f k false)

end
end Theory.MaxwellReadings.Radiation
