import Mathlib

/-! # Local experiments, the energy spectrum and a neutral pair

The eight predicates are propositions to supply to the relevant theorems.
In particular a probability comparison in two frames does not by itself
construct the group of transformations between those frames.
-/
namespace FromAxioms.SourceNode
open Set Filter Topology
open scoped NNReal
noncomputable section
section LocalPhysics
variable {Frame Protocol Outcome Link Generator : Type*}

/-- A19. Labels identify the same local protocol and event in different
local inertial frames, with apparatus and outcomes transformed together. -/
def A19 (prob : Frame → Protocol → Outcome → ℝ) : Prop :=
  ∀ i j t e, prob i t e = prob j t e

/-- Link ranges over actual controlled influences. The elapsed time is signed. -/
def A20 (dt : Frame → Link → ℝ) : Prop := ∀ i l, 0 ≤ dt i l

/-- A21. The speed is common to all links and frames. Use the absolute
time difference here so that A21 does not encode A20. -/
def A21 (dt : Frame → Link → ℝ) (dist : Frame → Link → ℝ≥0) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i l, (dist i l : ℝ) ≤ c * |dt i l|

/-- A22. Generator ranges over defined physical time-translation generators.
Each spectrum can have its own lower bound. -/
def A22 (spectrum : Generator → Set ℝ) : Prop :=
  ∀ g, BddBelow (spectrum g)

end LocalPhysics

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

/-- A23. Nonnegative inward acceleration for the fixed neutral pair. -/
def A23 : Prop := ∀ r > clearance T, 0 ≤ T.bare T.pair r

/-- A24. Decay at infinite separation. -/
def A24 : Prop := Tendsto (T.bare T.pair) atTop (𝓝 0)

/-- A25. A nonzero inverse-power lower bound in magnitude for all large
separations. No specific exponent or asymptotic coefficient is assumed. -/
def A25 : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧
    ∀ r > R, c ≤ r ^ n * |T.bare T.pair r|

/-- A26. One lower fraction for every admissible shield and separation.
The product form also makes sense when the bare signal is zero. -/
def A26 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ b, ∀ r > clearance T, T.admissible T.pair b r →
    η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * T.screened T.pair b r

end Gravity
end
end FromAxioms.SourceNode
