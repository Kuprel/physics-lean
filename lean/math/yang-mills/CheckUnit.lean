import CheckUV
import math.WilsonUltraviolet
import CheckCuts
import math.WilsonRatios

/-!
# A test using one local energy insertion in each Wilson box

Compare two reflected variances of the same unit time increment.
Each comparison is in a single finite volume and at a single cutoff.
The site may vary with both indices. The comparison is equivalent
to a lower bound for the decay rate of the unselected energy pair.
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

def probe : Raw M.run.family := [(along 1, M.data.energy)]

theorem probe_future : M.probe ∈ Future M.run.family :=
  (single M.data.energy (show 0 < time (along 1) by rw [along_time]; norm_num)).property

theorem probe_trace {t : ℝ} (a : 0 ≤ t) :
    tracePair M.data.lattice M.hierarchy M.probe t = M.energyPair (2+t) := by
  have b : 0 < time (along 1) := by rw [along_time]; norm_num
  have c : 0 < time (along 1 + along t) := by rw [shift_time]; exact add_pos_of_pos_of_nonneg b a
  have d := M.data.single_pair M.data.energy b t c
  rw [along_time,mul_one] at d
  exact d

/-- The Wilson wall variance for the increment between times i+1 and i+2. -/
def reading := measured M.data.lattice M.data.periods 1 M.probe

def room (b : ℕ × ℕ) := horizon M.run.family 1 (M.data.periods b.1)

end MatchedModel

end
end WilsonPublicCheck
