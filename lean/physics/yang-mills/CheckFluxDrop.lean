import CheckRadialDrop
import math.WilsonFluxDrop
import math.WilsonCheckFacts

/-!
# A six-reading drop before the last time in the triple

The result holds from the first sampled separation. The comparison
reading in the margin is the first sampled time at or beyond the
Euclidean radius of the last axial measurement.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ} {s K D : ℝ}

theorem lateral_limit (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    Tendsto (fun b => M.lateral b n i s) latticeLimit (𝓝 (M.offAxis i n s)) := by
  simp only [lateral,dite_eq_left a]
  exact M.response_limit n _

end MatchedModel
end
end WilsonPublicCheck
