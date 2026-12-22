import math.LightFrontMotion
import physics.LightFrontCut

/-!
# Motion of the specified transverse region

A step of the cut multiplies a one-particle wave function by the
corresponding phase precisely on that region. It advances the first
channel by the given affine distance and leaves the second fixed.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

namespace Region

variable (B : Region) (C : Cut)

theorem moved_pair (m r : ℝ) (f : Test × Test) :
    (B.step r).T (B.pair C m f) = B.pair (B.moveBy C r) m f := by
  rw [pair,pair,moved_T]

theorem forward (m : ℝ) (r : ℝ≥0) (f g : Test) :
    (B.step r).T (B.pair C m (f,g)) = B.pair C m (NullWedge.advance r f,g) := by
  simp only [pair,combine]
  rw [Cut.commute,map_add,on_here,on_there,ψ_advance]

theorem boosted (m t : ℝ) (f g : Test) : C.boostAt t (B.pair C m (f,g)) =
    B.pair C m (WedgeBoost.act (rapidity t) f,WedgeBoost.act (rapidity t) g) := by
  simp only [Cut.boostAt_apply,pair,C.T.symm_apply_apply,combine,map_add,
    Channel.extend_U,ψ_U]
  rw [show -π*(2*t) = rapidity t by unfold rapidity;ring]

end Region

end
end Theory.LightFront
