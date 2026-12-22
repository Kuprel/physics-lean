import math.EventClockForecast
import math.EventClockBudget

/-!
# A precision test using only two clocks

No image or reference angle is supplied. The pressure bound trades
a physical assumption for a reduction in the required observations.
Both clocks have a relative allowance of forty parts per million
on their decoded slopes and intercepts.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

def AngularRange (pass : Sky → Prop) (l h : ℝ) :=
  ∃ (axis : Sky) (α : ℝ), α ∈ Ioo (0:ℝ) (π/2) ∧
    (∀ y, pass y ↔ cos α ≤ axis.dot y) ∧ l < degrees α ∧ degrees α < h

end
end Theory.EventGeometry.Spherical
