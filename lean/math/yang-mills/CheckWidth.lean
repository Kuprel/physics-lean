import CheckSpatial
import math.WilsonWidth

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

def stamp (n : ℕ) := 2 + 2*(n:ℝ)

theorem stamp_pos (n : ℕ) : 0 < stamp n := by unfold stamp; positivity

theorem stamp_next (n : ℕ) : stamp (n+1) = stamp n + 2 := by
  simp only [stamp,Nat.cast_succ]
  ring

theorem stamp_limit : Tendsto stamp atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))

def spatialLoss (n : ℕ) (s : ℝ) :=
  transverse timeAxis (increment timeAxis M.data.density) (stamp n) s

end MatchedModel

end
end WilsonPublicCheck
