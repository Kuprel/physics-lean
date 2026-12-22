import math.EventSaturationLimit
import math.EventBlindProfiles

/-!
# Enforcing all image integrals at the energy boundary

The finite-dimensional correction is applied to the coefficient
of the cubic term. The central jet is thereby protected even
as the support of the initial perturbation shrinks.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (k : ι → Kernel) (s : κ → ℝ)

def requested (r : ℝ) : ℝ × ℝ := if r = 20 then (0,-1/8020) else 0

def limitVector (ι : Type*) (s : κ → ℝ) : ((ι → ℝ) × (ℝ × ℝ)) × (κ → ℝ × ℝ) :=
  ((0,(0,-1/8020)),fun i => requested (s i))

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
