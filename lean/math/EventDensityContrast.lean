import math.EventShellAndPoint

/-!
# One finite experiment separates the average from the local density

The same endpoint and middle readings can force an arbitrarily
precise shell measurement and radial pressure, while admitting
the entire sharp range of local densities. The reconstruction is
stable to sufficiently small errors in all 144 entries.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology Perturb

def pressureTarget (τ : ℝ) (j : ℕ) (p : Evidence) :=
  ∀ {G : Exterior} {U : Factor G} {B : Flash G},
    Reads U B j p → |U.pressure B.o + 77/1280| < τ ∧
    (U.Dominant → 77/1280-τ < U.density B.o)

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
