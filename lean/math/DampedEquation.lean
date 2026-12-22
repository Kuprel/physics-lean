import math.DampedEdge
import math.LaplaceDerivative
import math.EnergyInversion
import math.RadialShellLaplacian

/-!
# The radial equation for an arbitrary matched energy

After removing the first derivative, the remaining force is a
positive mixture, even after subtracting the squared threshold.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

def forceExcess (A : Data) (t : ℝ) := factor t * (A.L t - A.rate^2*A.Y t)

def current (A : Data) (t : ℝ) := factor t * (A.X t - 7/(2*t)*A.Y t)

theorem reduced_diff (A : Data) (p : 0 < t) :
    HasDerivAt (reduced A) (-current A t) t := by
  refine ((factor_diff p).mul (A.dy t p)).congr_deriv ?_
  rw [current]
  ring

theorem current_diff (A : Data) (p : 0 < t) :
    HasDerivAt (current A) (-(factor t*A.L t + reduced A t * (35/4/t^2))) t := by
  have e := (hasDerivAt_const t (7:ℝ)).div ((hasDerivAt_id' t).const_mul 2) (by positivity)
  refine ((factor_diff p).mul ((A.dx t p).sub (e.mul (A.dy t p)))).congr_deriv ?_
  simp only [reduced,Pi.div_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

end
end Theory.DampedRadial
