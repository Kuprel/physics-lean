import math.HorizonReadings
import physics.Axioms
import physics.MatterCalibration
import physics.RecordSignals
import physics.ExperimentalConditions

namespace Theory.HorizonReadings
noncomputable section
open Real Axioms ExperimentalConditions RecordSignals RindlerThermometer
open ModeCount RindlerMixing

variable {h k c a ω T g : ℝ}

variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Experiment F X E}

/-- Use the maximum attainable signal speed for the proper-time
conversion. The least period, two field rates and equilibrium
calibration are conclusions of the calculation. -/
theorem thermometry (bound : A24 D.elapsed D.distance)
    (trials : TripReplay D) (hh : 0 < h) (hk : 0 < k) (ha : 0 < a)
    (hw : 0 < ω) (hg : g ≠ 0) :
    let c := D.limit
    0 < c ∧ IsGreatest D.speeds c ∧ Least c a (2 * π * c / a) ∧
    0 < up g c a ω ∧ 0 < down g c a ω ∧
    (∀ P, Least c a P → up g c a ω / down g c a ω = exp (-(P * ω))) ∧
    (∀ T, balanced h k g c a ω T ↔
      up g c a ω / down g c a ω = exp (-(h * ω) / (k * T))) ∧
    ∃! T, 0 < T ∧ ∀ ν : ℝ, 0 < ν → ∀ r : ℝ, r ≠ 0 → balanced h k r c a ν T := by
  obtain ⟨hc,top⟩ := RecordSignals.attained bound trials
  obtain ⟨hu,hd,field⟩ := rates hc ha hw hg
  exact ⟨hc, top, least_period hc ha, hu, hd, field, fun _ => calibration hc ha hw hg,
    common_temperature hh hk hc ha⟩

/-- Recover the original temperature predicate as well as existence
and uniqueness of the equilibrium for any one working detector. -/
theorem horizon_temperature (bound : A24 D.elapsed D.distance)
    (trials : TripReplay D) (hh : 0 < h) (hk : 0 < k) (ha : 0 < a)
    (hw : 0 < ω) (hg : g ≠ 0) :
    let c := D.limit
    let θ := h * a / (2 * π * c * k)
    0 < θ ∧ balanced h k g c a ω θ ∧
      PhysicalInputs.ThermalReading (Unruh.vacuumOnWorldline c a) θ h k ∧
      ∀ T, 0 < T → balanced h k g c a ω T → T = θ := by
  obtain ⟨hc,_,_,_,_,field,inst,_⟩ := thermometry bound trials hh hk ha hw hg
  have pos : 0 < h * a / (2 * π * D.limit * k) := by positivity
  have contact := (equilibrium hh hk hc ha hw hg pos).mpr rfl
  exact ⟨pos,contact,
    MatterCalibration.thermometer _ pos hk hw ((inst _).mp contact) field,
    fun _ ht test => (equilibrium hh hk hc ha hw hg ht).mp test⟩
end
end Theory.HorizonReadings
