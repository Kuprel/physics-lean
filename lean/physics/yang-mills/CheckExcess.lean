import CheckPower
import math.WilsonMass

/-!
# Strict excess at every finite separation
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

theorem energy_anti : AntitoneOn M.energyPair (Ioi 0) := M.data.axis_anti _

end MatchedModel

end
end WilsonPublicCheck
