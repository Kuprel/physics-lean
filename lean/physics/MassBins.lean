import math.MassBins
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open MeasureTheory Filter Topology Set ExperimentalConditions
open scoped ENNReal

/-- The finite splitting and exhaustion tests follow from countable additivity. -/
theorem ExperimentalConditions.MassCounter.toRefinement {N : Set ℝ → ℝ≥0∞} (c : MassCounter N) : BinCounts.Refinement N :=
  BinCounts.of_additive (c.finite ∅ isCompact_empty) c.additive

namespace MassBins
variable {N : Set ℝ → ℝ≥0∞} (c : MassCounter N)

def measure (c : MassCounter N) : Measure ℝ :=
  BinCounts.measure c.toRefinement

theorem count {s : Set ℝ} (hs : MeasurableSet s) : measure c s = N s :=
  BinCounts.count c.toRefinement hs

instance locallyFinite : IsFiniteMeasureOnCompacts (measure c) :=
  finite_on_compacts (fun _ => count c) c.finite

theorem support : ∀ᵐ s ∂measure c, 0 ≤ s :=
  nonnegative_support (fun _ => count c) c.negative
end MassBins
end
end Theory
