import math.CalibrationTests
import physics.CompactDevices
import physics.OperationConditions
import math.LaboratoryCalibration
import physics.SourceReconstruction

namespace Theory
noncomputable section
open Set StateCount Laboratory Axioms Reconstruction

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Group G] [TopologicalSpace G] {ρ : G →* (V →L[ℝ] V)} {S : Set V}

namespace LaboratoryNames

/-- Compact settings acting continuously give a closed image. -/
theorem closed_image (h : CompactSettings ρ) : ClosedControls ρ :=
  ClosedControls.of_settings h

theorem paths (reach : PureTransport ρ S) (h : CompactSettings ρ) :
    BitCoords.PurePaths ρ S :=
  paths_of_sector reach (control_lifting h)

end LaboratoryNames
end
end Theory
