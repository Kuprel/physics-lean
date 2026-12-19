import math.MatrixIdle
import math.DeviceExample
import physics.OperationalRegisters

namespace Theory.DeviceExample
open Matrix QuantumOperations QuantumCone ManyTables QuantumExample QuantumSystems
open ModelOperations UnitaryActions KadisonWigner QuantumPairExample LocalExperiments
open OperationalRegisters StateAutomorphisms TableLocality ManyBitPauli
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

/-- Both placements use the same quantum family. -/
theorem idle_either : Axioms.IdleExtensions model.tables family := ⟨idle,right_idle⟩

theorem devices : Devices model.tables sites pairChanges standard family := by
  refine ⟨fun n _ => normalized n,?_,fun n _ => ⟨(circuits _).mix,(circuits _).before⟩,?_,idle⟩
  · intro n hn p hp
    have h (i) : p i ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hp i with e|e <;> simp [e]
    exact (consistent n hn).processing _ (family _).changes.one_mem p h
  · exact fun n _ => pair_use n

end
end Theory.DeviceExample
