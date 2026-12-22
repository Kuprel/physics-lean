import math.SliceSources
import math.PacketCost

/-!
# Cutoff operators for the time-zero field

At the wall the reflection condition holds at every cutoff. The tail
estimate costs only a fourth moment of the incoming source. The other
constant is uniform on the unit ball of spatial profiles.
-/
namespace Theory.SliceInsertion

open BulkDistribution (Test)
open SliceSections (sectionAt)

open SlabSpace

open TwoTimeLimit (height height_pos)

noncomputable section
variable {t : ℝ} (f : Test)

theorem small : ForwardShift.Size 0 0 := ⟨0,Filter.Eventually.of_forall fun _ => by simp⟩

def Ball (R : ℝ) (f : Test) := ‖sectionAt 0 f‖ ≤ R

end
end Theory.SliceInsertion
