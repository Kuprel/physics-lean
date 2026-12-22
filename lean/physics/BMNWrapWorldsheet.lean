import math.BMNWrapWorldsheet
import physics.BMNWrapAgreement
import physics.BMNWrapPrecision

/-!
# The two complex forward factors give the finite-size energy
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real MeasureTheory
open Complex (I)

theorem worldsheet :
    HasSum (fun m : ℕ => (∫ x, (forward ((m:ℝ)+1) x).re)/(2*π))
      (gaugeCoeff-asymptoticCoeff) := by
  have e : gaugeCoeff-asymptoticCoeff = shift := by
    rw [← coefficients_equal,stringCoeff,has_sum.tsum_eq,add_sub_cancel_left]
  simp only [e,product,Complex.ofReal_re]
  exact has_sum

end
end Theory.PlaneWave.Wrapping
