import math.NullBoostDensity
import math.NullPhysicalGenerator

/-!
# The derivative of the measured pairing under the integral

Differentiate the full pairing under the two integrals on the
coherent core. The derivative is precisely the density used in the
right charge. A disk boundary has zero transverse measure.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

def offset (z : ℂ) (A t : ℝ) : ℂ → ℝ := (Disk.disk z A).indicator (fun _ => t)

theorem offset_meas (z : ℂ) (A t : ℝ) : Measurable (offset z A t) :=
  measurable_const.indicator measurableSet_closedBall

theorem offset_bound (z : ℂ) (A t : ℝ) (y : ℂ) : ‖offset z A t y‖ ≤ ‖t‖ := by
  by_cases i : y ∈ Disk.disk z A <;> simp [offset,i]

end Core

end
end Theory.NullStress
