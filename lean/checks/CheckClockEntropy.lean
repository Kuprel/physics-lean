import physics.ConicalClockError

/-! # The return probabilities, the fourth test and the state count -/
namespace CheckClockEntropy
noncomputable section
set_option autoImplicit false
open Theory.ThermalSphere.Clocks
open Filter Topology Real

theorem prediction :
    1148/1000000 < forecast sites data 64 ∧ forecast sites data 64 < 1158/1000000 := by
  rw [fourth_clock.1]
  norm_num

theorem triple :
    inferredArea sites 16 data = 6144*π ∧
    forecast sites data 64 = 4/3469 ∧
    Tendsto (fun s => ratio (stations s) 48 16 data) atTop (𝓝 (1/4)) :=
  ⟨calibrated.2.2.2.2,fourth_clock.1,clock_quarter⟩

#print axioms Theory.ThermalSphere.Clocks.flow
#print axioms normalized
#print axioms probability
#print axioms recover
#print axioms coefficients
#print axioms fourth
#print axioms decode
#print axioms ambiguity
#print axioms boundary
#print axioms escape_from_record
#print axioms read_area
#print axioms states_of_record
#print axioms identifies
#print axioms common_area
#print axioms Theory.ThermalSphere.Clocks.multiplicity
#print axioms entropy_cost
#print axioms readings
#print axioms Theory.ThermalSphere.Clocks.limit
#print axioms quarter
#print axioms scale_survey
#print axioms same_probabilities
#print axioms observed
#print axioms fourth_clock
#print axioms calibrated
#print axioms runs_all
#print axioms area_at_scale
#print axioms twice_as_many
#print axioms clock_quarter
#print axioms robust
#print axioms prediction
#print axioms triple

end
end CheckClockEntropy
