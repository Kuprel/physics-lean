import math.EventTwinProfile
import math.EventTwoSkies
import math.EventAreaAmbiguity
import math.EventTwoForecast

/-!
# A single experiment cannot determine the area under dominant energy

Two distinct spherical exteriors give exactly the same tidal history,
and so the same raw clock tables at every time in every orientation.
Even a decoder given the time labels and the entire history would fail.
-/

namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Orbital JacobiEvolution.Coupled Set Filter Topology Matrix

def localB := vacuum.site 36 (by norm_num [vacuum])

theorem vac_q : localB.q = 1/2 := by
  rw [localB,vacuum.site_q]
  exact examples.1

def history (S : Site) (Q : Mat) (t : ℝ) := Full.sample (S.experiment Q) t

theorem vacuum_area : vacuum.area = 16*π := by
  rw [Exterior.area]
  change 4*π*4 = _
  ring

end
end Theory.EventGeometry.Spherical.Twin
