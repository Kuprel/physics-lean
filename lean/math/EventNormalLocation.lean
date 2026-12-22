import math.EventTwoForecast
import math.EventNormalCrossing

/-!
# Locating the two-probability reading between the reference clocks

The measured normal tide is A/Q. Its size first places the unlabelled
orbit between the two other orbits. Monotonicity of the area estimate
then tightens both its slope and its intercept.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

theorem Exterior.q_increasing (G : Exterior) {x y : ℝ} (a : G.p < x) (b : x < y) :
    G.Q x < G.Q y := by
  have v := (G.hp.trans a).le
  have k := (G.strict_support v b).2
  have d := mul_lt_mul_of_pos_left (G.anti v (v.trans b.le) b) (G.p_pos.trans a)
  rw [Exterior.line] at k
  rw [Exterior.Q]
  linarith only [k,d]

namespace Normal

def predicted : Window := ⟨⟨0.0013695,0.001374⟩,⟨0.6665,0.66681⟩⟩

end Normal
end
end Theory.EventGeometry.Spherical
