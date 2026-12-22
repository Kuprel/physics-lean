import math.EventCubicCorrection

/-!
# Convergence to an invisible radial null boundary

The perturbation tends uniformly to zero. Off the target its
first derivative tends to zero as well. At the target it has
the derivative required to saturate the null inequality.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

theorem balance (n : ℕ) (t : ℝ) :
    (n:ℝ)*t^2*fade n t^2 = fade n t - fade n t^2 := by
  unfold fade
  field_simp
  ring

theorem local_abs {r : ℝ} (h : r ∈ window 20) : |r-20| ≤ 1 := by
  obtain ⟨m,l⟩ := h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
