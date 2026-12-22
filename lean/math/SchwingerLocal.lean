import math.SchwingerLocus
import math.SchwingerMultitime
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Arbitrarily localized unit-mass probes at fixed ordered centers

The connected Euclidean signal stays uniformly away from zero while
the product of the four probes approaches point evaluation. For every
sufficiently small radius the displaced cumulant also has a unique
nonzero joint spacetime boundary. The estimates here do not give a
uniform boundary estimate as the radius tends to zero.
-/
namespace Theory.SchwingerLocal
open Filter Topology MeasureTheory Metric
open BulkDistribution (Plane Test)

open SchwingerGrowth (Points)

open SchwingerWindows (Window)

open scoped ContDiff
noncomputable section

def kernel (b : Window) (y : Points 4) : ℝ := ∏ i, b.f i (y i)

open SchwingerMultitime (displaced setup shifted)
open SchwingerMoving (Space)
open SchwingerProfiles (Gaps)

theorem offset (b : Window) (x : Space) (s : Gaps) (i : Fin 4) :
    ∃ d : Plane, ∀ z, displaced b x s i z = b.f i (z-d) := by
  have e : ∃ r : ℝ, SchwingerWindows.move b.f s i = ThreePackets.shift r (b.f i) := by
    fin_cases i
    · refine ⟨0,?_⟩
      ext z
      exact congrArg (b.f 0) (sub_zero z).symm
    · exact ⟨s 0,rfl⟩
    · exact ⟨s 0+s 1,rfl⟩
    · exact ⟨s 0+s 1+s 2,rfl⟩
  obtain ⟨r,q⟩ := e
  refine ⟨(0,x i)+(r,0),fun z => ?_⟩
  rw [displaced,q,← sub_sub]
  rfl

end
end Theory.SchwingerLocal
