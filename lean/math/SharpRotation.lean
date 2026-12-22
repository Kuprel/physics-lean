import math.SharpIntegration
import math.SharpEuclidean

/-!
# The rotation identity with one localized slot

Hold the other sharp fields fixed. At ordered times the rotational
variation is the average of a continuous expression in the analytic
moments and their time derivatives. This removes the potentially
singular derivative of the shrinking bump.
-/
namespace Theory.SharpRotation
open Filter Topology MeasureTheory Function Complex

open BulkDistribution (Test)

open PlaneWard (X)
open SliceSmooth (time space)
open SliceMaps (restrict)

open SharpAnalytic (tube)
open FiniteTube (axis)
open SectionDecay (Times Profiles)
open SliceApprox (ρ)
open SharpBump (probe)
noncomputable section
variable {k : ℕ} {t r : ℝ}

theorem axis_cont : Continuous (axis : Times k → TimeGaps.Points k) := by
  apply continuous_pi
  intro i
  unfold axis
  fun_prop

end
end Theory.SharpRotation
