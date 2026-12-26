import CheckFluxDrop
import math.WilsonBendRate
import math.WilsonCheckFacts

/-!
# A negative reading relative to the same-time Wilson signal

At arbitrarily late separations the negative reading has a uniform
fraction of the original reflected square. This gives a one-sided
tail test. Only the negative part outside the square-root ball, up to
the last time in the triple, needs to be controlled.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {n : ℕ} {s D : ℝ} {i : Axis}

/-- A weak lower bound suffices on a single spatial axis. At each
separation and each tested radius it can hold on its own cofinal
set of periods and cutoffs. -/
def TailFloor (i : Axis) (D : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 (stamp n+2), D < s^2/stamp n →
    ∃ᶠ b in latticeLimit, -(M.reading b n / 15000) ≤ M.lateral b n i s

end MatchedModel

end
end WilsonPublicCheck
