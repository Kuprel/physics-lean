import math.MassBins
import physics.Axioms
import physics.SpectrumAxioms

namespace Theory
noncomputable section
open MeasureTheory Filter Topology Set Axioms
open scoped ENNReal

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
