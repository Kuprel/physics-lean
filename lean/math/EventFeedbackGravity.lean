import math.EventFeedbackScale
import math.EventFeedbackFrame

/-!
# Both components of the gravitational response

The scale and elapsed time give the expansion rate H. The proper
derivative K follows by differentiating that rate. All four diagonal
and all off-diagonal source components follow at once.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

namespace World
variable (W : World) {x : ℝ}

def H (x : ℝ) := W.v x/W.size x^2
def K (x : ℝ) := W.κ*W.F.A/(6*W.size x^3) - 2*(W.H x)^2

theorem positive (p : 0 ≤ x) : 0 < W.H x :=
  div_pos (W.fast p) (sq_pos_of_pos (W.large p))

theorem time_rate (p : 0 ≤ x) : W.size x^2*W.H x = W.v x :=
  mul_div_cancel₀ _ (sq_pos_of_pos (W.large p)).ne'

theorem derivative (p : 0 ≤ x) : HasDerivAt W.H (W.size x * W.K x) x := by
  have u := W.large p
  apply ((W.dv x).div ((W.dsize x).pow 2) (pow_ne_zero _ u.ne')).congr_deriv
  simp only [Pi.pow_apply,K,H,Nat.cast_ofNat,pow_one,show 2-1=1 from rfl]
  field_simp

theorem temporal (p : 0 ≤ x) :
    3*W.H x^2 = W.κ*W.F.density (W.size x) := by
  have u := W.large p
  rw [H,div_pow,← mul_div_assoc,W.constraint,Fluid.density]
  field_simp

theorem spatial (p : 0 ≤ x) :
    2*W.K x + 3*W.H x^2 = -(W.κ*W.F.pressure (W.size x)) := by
  have q := W.temporal p
  have r := W.F.trace (W.large p)
  rw [K]
  linear_combination (-q - W.κ*r) / 3

theorem focuses (p : 0 ≤ x) :
    -2*W.K x = W.κ*(W.F.density (W.size x)+W.F.pressure (W.size x)) := by
  linarith only [W.temporal p,W.spatial p]

theorem curvature (x : ℝ) :
    Lovelock.scalar (jet (W.H x) (W.K x)) = W.κ*W.F.A/W.size x^3 := by
  rw [scalar_frame,K]
  ring

theorem curved (p : 0 ≤ x) :
    0 < Lovelock.scalar (jet (W.H x) (W.K x)) ∧ W.K x + W.H x^2 < 0 := by
  have g := W.gravity
  have u := W.large p
  have d := W.F.dust
  rw [W.curvature x]
  have j := mul_pos g (W.F.conditions u).1
  have e := W.positive p
  exact ⟨by positivity,by nlinarith only [j,W.spatial p,sq_pos_of_pos e]⟩

theorem full (p : 0 ≤ x) :
    FlatExpansion.source (W.size x) (W.H x) (W.K x) 0 =
    FlatExpansion.isotropic (W.κ*W.F.density (W.size x))
      (W.size x^2*(W.κ*W.F.pressure (W.size x))) := by
  rw [FlatExpansion.components (W.large p),add_zero,zero_sub]
  exact ⟨W.temporal p,W.spatial p⟩

theorem every_law (p : 0 ≤ x) {T : Lovelock.Natural} (v : Calibrated T W.κ) :
    T.components (jet (W.H x) (W.K x)) =
      diagonal (W.F.density (W.size x)) (W.F.pressure (W.size x)) :=
  (v.metric (W.large p) _ _ _ _).mpr (W.full p)

end World

end
end Theory.EventGeometry.Feedback
