import math.EventCubicEnergy
import physics.EventCubicCorrection
import physics.EventFlashTest

/-!
# Stability of the energy inequality with a cubic correction

Arbitrary small first-derivative errors would not suffice at
a point of equality. In the chosen subspace the correction to
the inequality is at most a known constant times displacement
squared, which is absorbed even at the limiting profile.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

namespace Saturation

theorem stable (n : ℕ) {g : jets 20} (h : ‖onWindow 20 g‖ ≤ 1/50000) :
    Allowed (profile n + cube g) := by
  intro r w
  have z : |r-20| ≤ 1 := abs_le.mpr ⟨by linarith only [w.1],by linarith only [w.2]⟩
  have v := residual z ((control g r).1.trans h) ((control g r).2.trans h)
  rw [P,add_sub_cancel] at v
  change 0 ≤ 1+(((profile n).val r).1+((cube g).val r).1) +
    (r^3+r)*(((profile n).val r).2+((cube g).val r).2)
  rw [third]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg (r-20)),quadratic n z]

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
