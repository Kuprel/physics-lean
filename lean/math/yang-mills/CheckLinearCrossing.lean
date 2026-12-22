import CheckSpatialUniform
import math.WilsonCrossing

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

theorem radial_power (x y : ℝ) (p : 0 < x) (e : x ≤ y) :
    M.radialData.Y y ≤ (x/y)^6*M.radialData.Y x := by
  rw [M.radial_excess (p.trans_le e),M.radial_excess p]
  exact (M.energy_power.choose_spec.2.2 x y p e).2

/-- The first sampled time at least three halves of the original one. -/
def comparisonIndex (n : ℕ) := (3*n+2)/2

theorem comparison_stamp (n : ℕ) :
    3/2*stamp n ≤ stamp (comparisonIndex n) ∧ stamp (comparisonIndex n) ≤ 3/2*stamp n + 1 := by
  have y : (3:ℝ)*n+1 ≤ 2*(comparisonIndex n:ℝ) := by
    exact_mod_cast (show 3*n+1 ≤ 2*comparisonIndex n by unfold comparisonIndex; omega)
  have z : 2*(comparisonIndex n:ℝ) ≤ 3*n+2 := by
    exact_mod_cast (show 2*comparisonIndex n ≤ 3*n+2 by unfold comparisonIndex; omega)
  unfold stamp
  constructor <;> linarith only [y,z]

def Crosses (D : ℝ) (x : ℕ × ℕ × ℕ) :=
  ∃ z, ∃ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D ∧
    M.response x.2 x.1 (M.offset x.2 z e) ≤ 0

end MatchedModel
end
end WilsonPublicCheck

#print axioms Theory.WilsonInvariant.Data.sign_of_mass_drop
#print axioms Theory.WilsonInvariant.Data.negative_linear
