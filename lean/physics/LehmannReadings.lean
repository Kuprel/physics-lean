import math.LehmannReadings
import physics.ConnectedSpectrum
import physics.MassBins
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open MeasureTheory Set ExperimentalConditions SpinFrame WightmanDomain GramCompletion
  TranslationAlgebra ConnectedSpectrum
open scoped ENNReal

theorem ExperimentalConditions.SpectralScan.bins {T : Type*} {N : Set ℝ → ℝ≥0∞}
    {a : T → Four → ℂ} {ν : T → Measure Four} (h : SpectralScan N a ν) (f : T)
    (U : Set Four) (hU : MeasurableSet U) :
    MassBins.Bracket N (LehmannReadings.inBin (ν f) U) (LehmannReadings.rate (a f) U) :=
  ⟨h.lower f U hU,h.upper f U hU⟩

namespace LehmannReadings

variable {T : Type*} {N : Set ℝ → ℝ≥0∞} {a : T → Four → ℂ}
  (c : MassCounter N)

variable [MulAction Shift T] {w : Moments T} {M : Model w.core}
  (D : Motion M Shift)
  (h : ∀ l r : List T, Continuous (fun g : Shift => w.W (l ++ r.map (g • ·))))

include c in
theorem kallen_lehmann (scan : SpectralScan N a (signal D h)) :
    ∃ ρ : Measure ℝ, IsFiniteMeasureOnCompacts ρ ∧ (∀ᵐ s ∂ρ, 0 ≤ s) ∧
      (∀ B, MeasurableSet B → ρ B = N B) ∧ ∀ f,
      IsolatedMass.masses (signal D h f) = ρ.withDensity (rate (a f) univ) ∧
      ∀ L, twoPoint w f L =
        ∫ s, ∫ q : Space, (gain (a f) (s,q)).toReal • timeKernel L (point (s,q)) ∂volume ∂ρ := by
  refine ⟨MassBins.measure c,inferInstance,MassBins.support c,fun _ => MassBins.count c,
    fun f => ⟨smeared (fun _ => MassBins.count c) scan.measurable scan.bins f,fun L => ?_⟩⟩
  exact (connected_fourier D h f L).symm.trans (integrate (fun _ => MassBins.count c) scan.measurable scan.bins f L)

/-- Remove the known detector response from the mass law of the
vacuum-subtracted vector. Only masses invisible to this particular
smearing have to be left out. -/
theorem recover_masses (scan : SpectralScan N a (signal D h)) (f : T) :
    (IsolatedMass.masses (signal D h f)).withDensity (fun s => (rate (a f) univ s)⁻¹) =
    (MassBins.measure c).restrict {s | rate (a f) univ s ≠ 0} := by
  let r := rate (a f) univ
  let ρ := MassBins.measure c
  have hr : Measurable r :=
    ((measurable_gain (scan.measurable f)).indicator
      (measurable_point MeasurableSet.univ)).lintegral_prod_right'
  have hs : MeasurableSet {s | r s ≠ 0} := (hr (measurableSet_singleton 0)).compl
  have lim : (∫⁻ s, r s ∂ρ) ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    change (MassBins.measure c).withDensity (rate (a f) univ) univ ≠ ∞
    rw [← smeared (fun _ => MassBins.count c) scan.measurable scan.bins f,IsolatedMass.masses]
    exact measure_ne_top _ _
  rw [smeared (fun _ => MassBins.count c) scan.measurable scan.bins f]
  change (ρ.withDensity r).withDensity r⁻¹ = ρ.restrict {s | r s ≠ 0}
  rw [← withDensity_mul ρ hr hr.inv,← withDensity_indicator_one hs]
  apply withDensity_congr_ae
  filter_upwards [ae_lt_top hr lim] with s fin
  by_cases z : r s = 0
  · simp [z]
  · rw [indicator_of_mem (show s ∈ {s | r s ≠ 0} from z),Pi.mul_apply,Pi.inv_apply,
      ENNReal.mul_inv_cancel z fin.ne,Pi.one_apply]

theorem identify (scan : SpectralScan N a (signal D h)) (f : T)
    (seen : ∀ᵐ s ∂MassBins.measure c, rate (a f) univ s ≠ 0) :
    (IsolatedMass.masses (signal D h f)).withDensity (fun s => (rate (a f) univ s)⁻¹) =
    MassBins.measure c := by
  rw [recover_masses c D h scan f]
  exact Measure.restrict_eq_self_of_ae_mem seen

theorem projection (scan : SpectralScan N a (signal D h)) (f : T)
    (B : Set ℝ) (hb : MeasurableSet B) :
    ‖JointMomentum.P (translations D h) (IsolatedMass.measurable hb) (excitation M f)‖^2 =
    (∫⁻ s in B, rate (a f) univ s ∂MassBins.measure c).toReal := by
  have e := congrArg (fun μ : Measure ℝ => μ B) (smeared (fun _ => MassBins.count c) scan.measurable scan.bins f)
  simp only [IsolatedMass.masses,Measure.map_apply IsolatedMass.measurable hb,
    withDensity_apply _ hb] at e
  rw [(JointMomentum.spectral (translations D h)).2.2.2.2.1,Measure.real_def,← e]
  rfl
end LehmannReadings
end
end Theory
