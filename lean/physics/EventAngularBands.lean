import math.EventAngularBands
import physics.EventForty

/-!
# Outward degree bounds from exact inequalities for the squared sine

The upper estimate uses two applications of monotonicity starting
from the cubic lower estimate for sine. The lower estimate evaluates
that cubic at half the argument and uses the double-angle identity.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real

theorem Forty.degrees_bound {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (s : (forecastBand Forty.first Forty.second Forty.source).Holds (sin α^2)) :
    21.50 < degrees α ∧ degrees α < 22.94 :=
  degree_interval p ⟨(Forty.limits s).1.le,(Forty.limits s).2.le⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

end
end Theory.EventGeometry.Spherical
