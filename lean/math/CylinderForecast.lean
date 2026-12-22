import math.CylinderStress
import math.EventFeedbackTolerance

/-!
# Predicting a bulk return from three boundary readings

The hypotheses give the local response law for packet stress and specify
the phase ranges. All numerical inputs are returns on the boundary.
There are no time stamps or values of the coupling in the data.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Real EventGeometry.Feedback

structure Window (C : History) (s t : ℝ) : Prop where
  early : s ∈ C.D
  light_pos : 0 < C.η s
  light_le : C.η s ≤ π
  rest_le : C.τ s ≤ 4*π/3
  late : t ∈ C.D
  next_nonneg : 0 ≤ C.η t
  next_le : C.η t ≤ π

end
end Theory.Cylinder
