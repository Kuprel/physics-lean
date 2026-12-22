import math.EventSingleOrbit

/-!
# A criterion for arbitrary collections of clock tables

Assume at least one dominant-energy fit. The horizon area is
identifiable precisely when two distinct slopes have equal inferred
areas. An empty list, multiple readings of the same orbit, and all
positive-density surveys fall on the other side. Their possible areas
contain an open interval even with all clock histories fixed.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

variable {E : Type*} {P : E → Snapshot} {G : Exterior}

/-- A condition solely on the decoded tables. -/
def Agreement (P : E → Snapshot) :=
  ∃ i j, slope (P j) < slope (P i) ∧ estimate (P i) = estimate (P j)

namespace Fits
variable (f : Fits P G)

/-- A set of areas, holding fixed the entire family of clock experiments. -/
def possible :=
  {v : ℝ | ∃ (H : Exterior) (g : Fits P H), H.Dominant ∧ f.SameClocks g ∧ H.area = v}

end Fits
end
end Theory.EventGeometry.Spherical
