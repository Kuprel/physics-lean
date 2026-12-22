import CheckFluxDrop
import math.WilsonBendRate

/-!
# The decay rate of the axial second derivative

Positivity for the differentiated insertion gives monotonicity of the
logarithmic decay. Comparing a common mean value point with both ends
of each sampling interval identifies the limit.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open WilsonForms WilsonForms.Combo WilsonJet

namespace Width
variable {i : Index} {F : V → ℝ}

theorem clock_positive (a : PositiveTime i F) (h : Regular i F) :
    PositiveTime i (D i (D i F)) := by
  have p : Positive (kernel (above i) (mirror i) (fun _ _ : Unit => F)) :=
    a.pull (fun x : Unit × above i => atom x.2)
  have z := (lift_positive (up_open i) above_add (fun _ _ => h) p).pull
    (fun x : above i => atom (((),some (axis i)),x))
  simpa only [atom_pair,kernel,lifted,Option.map_some,mirror_axis,op] using! z

end Width

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def bendRate := M.radialData.curvatureRate

end MatchedModel
end
end WilsonPublicCheck
