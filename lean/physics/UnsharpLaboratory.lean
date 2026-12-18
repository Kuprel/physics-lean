import math.UnsharpObservations
import math.UnsharpLaboratory
import physics.Reconstruction
import physics.DeviceExample
import math.MatrixObservations
import physics.LaboratoryPairs
import physics.BinaryDiscrimination

open Theory.OperationalProperties

namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations QuantumCone StateAutomorphisms MatrixLabs
open StateCount TestCones Postselection Apart Laboratory Reconstruction Axioms
open ModelOperations
open scoped ComplexOrder

variable {n : ℕ}
local notation "V" => Space n
local notation "S" => Operations.states (family n)
local notation "w" => TestsFor.total (MatrixLabs.tests n)

theorem sequential (n : ℕ) : A2 (O n) := by
  intro g hg e he
  change Allowed e at he
  exact ⟨(DeviceExample.circuits n).before _ hg _ he.1,
    fun x hx y hy => he.2 _ (moves (family n) hg hx) _ (moves (family n) hg hy)⟩

end
end Theory.UnsharpLaboratory
