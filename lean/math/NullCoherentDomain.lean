import math.NullCanonicalEnergy
import math.ScalarPlaneQNEC
import math.NullCoreBounds

/-!
# Analytic regularity on the coherent core

For these vectors the section integrals, continuity, first moments
and point splitting all follow from the wave profiles. The condition
left to check for the entropy is finiteness at one earlier time.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace LinearDomain

structure Bounds (T : ℝ → ℂ → ℝ) : Prop where
  cont : Continuous (T 0)
  slices : ∀ (S : Set ℂ),
    (∀ u, IntegrableOn (T u) S) ∧
    Continuous (fun u => ∫ y in S, T u y) ∧
    Integrable (fun u => ∫ y in S, T u y) ∧
    Integrable (fun u => u * ∫ y in S, T u y)

end LinearDomain

end
end Theory.NullStress
