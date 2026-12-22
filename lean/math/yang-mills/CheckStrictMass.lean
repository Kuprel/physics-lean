import CheckUV
import math.WilsonUltraviolet

/-!
# Strict variation of the Wilson effective mass

For each matched refinement, every finite separation yields a positive
upper bound on the limiting rate. The limit at infinity remains to be
bounded away from zero.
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

def effectiveMass := M.radialData.localMass

theorem uv_mass : Tendsto (fun t => t * M.effectiveMass t) (𝓝[>] 0) (𝓝 4) :=
  M.radialData.scaled_mass M.amplitude_positive M.uv_excess

theorem mass_origin : Tendsto M.effectiveMass (𝓝[>] 0) atTop :=
  M.radialData.mass_diverges M.amplitude_positive M.uv_excess

theorem mass_continuous : ContinuousOn M.effectiveMass (Ioi 0) := by
  intro t b
  exact (((M.radialData.dl t b).continuousAt.div
    (M.radialData.dy t b).continuousAt (M.radialData.pos _ b).ne').sqrt).continuousWithinAt

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.uv_mass
