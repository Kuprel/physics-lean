import CheckTransport
import CheckMatched
import math.WilsonSlope

/-!
# From a single stress correlation to a gap of the selected Hamiltonian

The stress criterion is a sufficient hypothesis. The finite limit of
the scalar is proved. The exponential rate of approach is still needed.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Reflected

variable {G : {g : GaugeGroup // g.IsSimple}}

/-- The Euclidean data from the specified run, at its actual refinement. -/
def MatchedModel.data (M : MatchedModel G) : EuclideanData M.hierarchy where
  reference := maxwellReference G.val
  lattice := M.matching.lattice
  trajectory := M.matching.trajectory
  values := M.matching.kernels
  fixed := M.matching.fixedPeriodLimits
  periods := M.model.indices
  increasing := M.model.strict
  continuum := M.refinement.continuum
  stress := M.refinement.continuum.ward.some

end
end WilsonPublicCheck
