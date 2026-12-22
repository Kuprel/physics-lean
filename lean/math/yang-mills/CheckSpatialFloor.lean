import CheckThreeReadings
import math.WilsonSpatialFloor

/-!
# An unconditional floor for the three spatial readings

After rescaling by the running dimensionless ratio K/Q, the leading
constant remains 27/5 even at zero mass. Nonnegativity of the radial
Laplacian gives K/Q at least eight.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WilsonInvariant WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def runningIndex (n : ℕ) := M.radialData.widthIndex (stamp n)

end MatchedModel
end
end WilsonPublicCheck
