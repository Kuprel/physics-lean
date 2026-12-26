import CheckSpatialUniform
import math.WilsonCrossing
import math.WilsonCheckFacts

/-!
# Unconditional spatial sign changes in matched Wilson boxes

The first nonpositive response exists within distance 32 times the
physical time separation. The sharper square-root scale is the
remaining condition for the mass gap test.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ}

def Crosses (D : ℝ) (x : ℕ × ℕ × ℕ) :=
  ∃ z, ∃ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D ∧
    M.response x.2 x.1 (M.offset x.2 z e) ≤ 0

end MatchedModel
end
end WilsonPublicCheck

#print axioms Theory.WilsonInvariant.Data.sign_of_mass_drop
#print axioms Theory.WilsonInvariant.Data.negative_linear
