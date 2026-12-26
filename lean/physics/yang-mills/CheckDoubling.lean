import CheckLayers
import math.WilsonDoubling

/-!
# Comparing the energy signal across two distances

The degree-seven loss allows, for example, three powers from a sum
over a spatial region and two powers from each of two correlations.
Both measurements are in the same Wilson box at the same cutoff.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def DoubleTest : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ᶠ b in latticeLimit,
    M.reading b (2*n) ≤ C*((n:ℝ)+1)^7 * (M.reading b n)^2

end MatchedModel

end
end WilsonPublicCheck
