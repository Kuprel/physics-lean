import CheckLinearCrossing
import math.WilsonCheckFacts

/-!
# The first nonpositive spatial response

Test every physical point in a spatial ball, rounding in each finite
box. The threshold for the squared search radius divided by time is
(5 - √10) divided by the energy rate. The linear sign theorem guarantees
a nonempty search in all sufficiently late boxes.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {D d : ℝ} {x : ℕ × ℕ × ℕ}

/-- Infimum over the actual sign changes. A minimizer is unnecessary,
since rounding may make the contributing set half-open. -/
def firstCrossing (x : ℕ × ℕ × ℕ) :=
  sInf {d | M.Crosses d x}

theorem first_le (h : M.Crosses D x) : M.firstCrossing x ≤ D := by
  refine csInf_le ⟨0,?_⟩ h
  rintro _ ⟨z,_,u,_⟩
  exact (div_nonneg (sq_nonneg _) (stamp_pos _).le).trans u

end MatchedModel

end
end WilsonPublicCheck
