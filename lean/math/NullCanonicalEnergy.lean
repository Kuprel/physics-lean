import math.NullProbeBoost
import math.PatchQNEC

/-!
# The right canonical generator and its flux

Localize the scalar symplectic pairing to the right of the cut and
subtract the vacuum. Differentiate the modular orbit before integrating.
The boundary circle has zero area. The complement gives the same
contribution at every displacement, and the disk gives the first
moment of the vacuum-subtracted null stress.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open Metric CutEntropy

theorem ae_interior (z : ℂ) (A : ℝ) :
    ∀ᵐ y ∂volume.restrict (Disk.disk z A), y ∈ interior (Disk.disk z A) := by
  have e : ∀ᵐ y ∂(volume : Measure ℂ), y ∉ sphere z (Disk.radius A) :=
    ae_iff.mpr (by simp only [not_not]; exact Measure.addHaar_sphere volume z (Disk.radius A))
  apply (ae_restrict_iff' measurableSet_closedBall).mpr
  filter_upwards [e] with y hy h
  exact ball_subset_interior_closedBall (mem_ball.mpr
    (lt_of_le_of_ne (mem_closedBall.mp h) (mt mem_sphere.mpr hy)))

end
end Theory.NullStress
