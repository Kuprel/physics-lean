import Mathlib
import math.Irreducible

/-!
# Data for a pair of bodies and a screen

The record specifies functions of separation and the radii of the two
bodies. It imposes no force law.
-/
namespace Theory.StaticExperiments
open scoped NNReal
noncomputable section

section Gravity

/-- A witness for the fixed realizable experiment. Pair and Screen range
over physical pairs and admissible shield designs. The predicate admissible
specifies the tested shield positions. Both accelerations are signed inward.
screened is the source contribution after subtracting the shield's own pull. -/
structure StaticTest (Pair Screen : Type*) where
  pair : Pair
  sourceCharge : Pair → ℝ
  probeCharge : Pair → ℝ
  neutral : sourceCharge pair = 0 ∧ probeCharge pair = 0
  sourceRadius : Pair → ℝ≥0
  probeRadius : Pair → ℝ≥0
  bare : Pair → ℝ → ℝ
  screened : Pair → Screen → ℝ → ℝ
  admissible : Pair → Screen → ℝ → Prop

variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

/-- Disjoint bodies in the specified static regime. -/
def clearance : ℝ := T.sourceRadius T.pair + (T.probeRadius T.pair : ℝ)
end Gravity
end
end Theory.StaticExperiments
