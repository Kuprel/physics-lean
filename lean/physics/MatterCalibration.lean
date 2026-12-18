import math.MatterCalibration
import physics.PhotonSource

namespace Theory.MatterCalibration
noncomputable section
open Charges PhysicalInputs Filter Topology

/-- The same source data and the same four anomaly cancellations allow
both the five multiplets and an additional right-handed neutrino. -/
theorem content :
    PhotonSource.physics 1 ∧ Consistent (family (2/3) (-1)) ∧
    Consistent (familyWithNeutrino (2/3) (-1)) ∧
    ∀ q r, familyWithNeutrino (2/3) (-1) ≠ family q r := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,(charges_forced _ _).mpr ⟨rfl,rfl⟩,
    (charges_with_right_handed_neutrino _ _).mpr (by norm_num),?_⟩
  intro q r h
  have bad := congrArg List.length h
  simp [familyWithNeutrino,family] at bad
end
end Theory.MatterCalibration
