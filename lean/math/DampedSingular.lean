import math.DampedPole
import math.DampedScale
import math.LaplaceBind

/-!
# Recovering all singular weights from reduced energy readings

On every set of zero Lebesgue measure the reduced law agrees
with the original invariant mass law multiplied by an explicit
coefficient. The coefficient is positive at every positive mass.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem amplitude_measurable : Measurable amplitude :=
  (show Measurable (fun m : ℝ => 15*m^2) by fun_prop).mul (MassProfile.measurable 0).measurable

end
end Theory.DampedRadial
