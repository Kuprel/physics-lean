import math.EventTwinClock

/-!
# Distinct angular predictions at the same clock

The one-orbit ambiguity survives the dominant energy inequalities.
The two angular predictions here are for the observer moving with
the clock. Their size differs even after forgetting the cap axis.
-/
namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Orbital

def aperture (G : Exterior) (x : ℝ) := G.Q x/(x*(G.A G.p-G.A x))

end
end Theory.EventGeometry.Spherical.Twin
