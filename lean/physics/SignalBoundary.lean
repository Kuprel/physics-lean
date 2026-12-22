import math.SignalBoundary
import physics.SignalCompatibility

/-!
# One connected boundary for the field and the ordered windows

The sharp field integral agrees with the slab continuation on the
whole product of lower half-planes. This identifies its joint boundary
on arbitrary Schwartz tests in all seven displacement variables.
-/
namespace Theory.SignalBoundary
open Set Filter Topology MeasureTheory
open HeatWords (domain)
open HeatBoundary (lower)
open FiniteTube (axis)
open SchwingerWindows (Window)
open SchwingerMoving (Space Test Joint)
open SchwingerProfiles (Gaps)
open SchwingerMultitime (displaced setup shifted Represents spacetime)
open SchwingerParameters (tube)
open SignalCompatibility (W)
open SmearFourth (Weak)
noncomputable section
variable {ι : Type} [Fintype ι]

variable {t : ℝ} {ht : Weak t} (A : ScalarTransfer.Model ht) (b : Window)

theorem equality (x : Space) :
    EqOn (W A b x) (tube ht (setup b) (shifted b x)) (domain (Fin 3)) :=
  identity (fun Z d _ h => SignalCompatibility.analytic A b x Z d h)
    (SchwingerParameters.regular ht _ _).analytic (fun s p =>
      (SignalCompatibility.euclidean A b x s p).trans (SchwingerMultitime.euclidean ht b x s p).symm)

theorem regular (x : Space) : SchwingerUniqueness.Regular (W A b x) := by
  obtain ⟨c,d,B,p,g⟩ := SchwingerParameters.regular ht (setup b) (shifted b x)
  refine ⟨c.congr (equality A b x),d,B,p,fun z y h u m => ?_⟩
  have e : z ∈ domain (Fin 3) := fun i => neg_pos.mp (h.trans_le (m i))
  rw [equality A b x e]
  exact g z y h u m

theorem boundary (f : Test) :
    Tendsto (fun y => ∫ x : Space, ∫ u : Gaps, f (x,u) * W A b x (FiniteEdge.point y u))
      (𝓝[>] 0) (𝓝 (spacetime ht b f)) := by
  refine (SchwingerMoving.boundary ht (setup b) (SchwingerWindows.profile b).f f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have e (x : Space) (u : Gaps) := equality A b x (FiniteEdge.mem hy u)
  simp only [e,shifted]
include A in
theorem represents : Represents ht b (spacetime ht b) :=
  ⟨W A b,regular A b,SignalCompatibility.euclidean A b,boundary A b⟩

end
end Theory.SignalBoundary
