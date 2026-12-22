import math.EventSaturationMargin
import math.EventNarrowBump

/-!
# Compact support and a quadratic margin

Multiplying the tangent polynomial by a smooth cutoff and by
1/(1+n t²) preserves the one-sided inequality. The resulting
margin dominates t² throughout the support.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

theorem envelope {t : ℝ} (h : |t| ≤ 1) : peak t ≤ 1-t^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at u
  rw [peak,cap,Shell.cut,max_eq_left (sub_nonneg.mpr u)]
  exact pow_le_of_le_one (sub_nonneg.mpr u) (sub_le_self _ (sq_nonneg t)) (by decide)

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
