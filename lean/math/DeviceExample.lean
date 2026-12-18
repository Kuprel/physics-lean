import math.OperationalProperties
import math.StarGates
import math.SiteAxes
import math.QuantumLinks
import math.QuantumExample
import math.ChartOrientation

/-!
# Independent devices for complex matrix systems

Check the operational rules together on the very same family. In
particular tensoring by an idle wire is verified on the original
weighted tomography map, even for correlated inputs.
-/
namespace Theory.DeviceExample
open Matrix QuantumOperations QuantumCone ManyTables QuantumExample QuantumSystems
open ModelOperations UnitaryActions KadisonWigner QuantumPairExample LocalExperiments
open StateAutomorphisms TableLocality ManyBitPauli
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

theorem circuits (n : ℕ) : Readout.Circuits (family n) := by
  constructor
  · intro f hf g hg a b ha hb hab x hx
    exact convex_Icc (0 : ℝ) 1 ((family n).valid f hf hx) ((family n).valid g hg hx) ha hb hab
  · intro g hg f hf x hx
    exact (family n).valid f hf (moves _ hg hx)
end
end Theory.DeviceExample
