import math.EventDensityBoundary
import math.EventRadialRealization
import math.EventFullReadout

/-!
# All circular probe histories can miss the density

At finitely many sampled radii allow the entire probability history
of the circular Jacobi probe in any initial orientation. The density
range from the finite light experiment remains sharp.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open JacobiEvolution Coupled Orbital Spherical Spherical.Radial Spherical.Optics
open Spherical.Radial.Perturb

def Indistinguishable {G : Exterior} (U V : Factor G) (F : Flash G) :=
  ∀ (h : U.small F) (k : V.small F) (Q : Mat) (t : ℝ),
    Full.sample ((U.site F h).experiment Q) t =
      Full.sample ((V.site F k).experiment Q) t

theorem circular {G : Exterior} {U V : Factor G} {F : Flash G}
    (e : U.D F.o = V.D F.o) : Indistinguishable U V F := by
  intro h k Q t
  have r : U.site F h = V.site F k := by
    unfold Factor.site
    congr
  rw [r]

end
end Theory.EventGeometry.Crossing
