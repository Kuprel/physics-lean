import math.SharpBump
import physics.PlaneWard
import physics.SharpSmears

/-!
# Rotating a time-localized probe

The derivative of the normalizing bump can grow as the interval shrinks.
We isolate this term before taking any limits.
-/
namespace Theory.SharpBump
open Filter Topology MeasureTheory Set
open SmearFourth (Weak)
open BulkDistribution (Plane Test)
open SliceApprox (ρ bump smooth near smooth_apply)
open SliceSections (sectionAt insert)
open PlaneWard (generator X T X_read T_read)
open PlaneAction (rotation)
open SliceSmooth (time space)
noncomputable section
variable {t r : ℝ}

theorem split (ht : Weak t) (f : Test) (s : ℝ) (hr : 0 < r) (u : ℝ) :
    insert ht (probe f s hr) u =
      deriv (ρ s hr) u • insert ht (X f) u +
      ρ s hr u • (insert ht (time (X f)) u - u • insert ht (space f) u) := by
  have e : sectionAt u (probe f s hr) =
      deriv (ρ s hr) u • sectionAt u (X f) +
      ρ s hr u • (sectionAt u (time (X f)) - u • sectionAt u (space f)) := by
    ext x
    rw [SliceSections.apply,read]
    change _ = deriv (ρ s hr) u * ((1+|x|)^2 * X f (u,x)) +
      ρ s hr u * ((1+|x|)^2 * time (X f) (u,x) - u * ((1+|x|)^2 * space f (u,x)))
    ring
  unfold SliceSections.insert
  rw [e,map_add,map_smul,map_smul,map_sub,map_smul]

end
end Theory.SharpBump
