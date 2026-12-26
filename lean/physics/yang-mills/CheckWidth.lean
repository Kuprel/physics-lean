import CheckSpatial
import math.WilsonWidth
import math.WilsonCheckFacts

/-!
# Testing the spatial width of the energy increment

The comparison is uniform in the displacement. The time distances
are the same ones used for the finite Wilson wall measurements.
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
variable {r s α : ℝ}

def spatialLoss (n : ℕ) (s : ℝ) :=
  transverse timeAxis (increment timeAxis M.data.density) (stamp n) s

end MatchedModel

end
end WilsonPublicCheck
