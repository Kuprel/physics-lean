import math.NullCanonicalEnergy
import math.ScalarPlaneQNEC
import math.NullRightAlgebra
import math.NullCoherentSymbol

/-!
# Excitations confined to the opposite side

Translate the entire cut back by a fixed affine distance. A real
packet reflected to the opposite half-line gives a coherent vector
created by an operator in the commutant of every later right algebra.
The same vector works for all centers and all areas.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open RelativeGraph

def shifted (C : Cut) (l : ℝ) : Cut :=
  ⟨fun y => C.height y + l,C.measurable.add_const _⟩

end
end Theory.NullStress
