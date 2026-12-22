import math.NullGeneratorIdentity
import math.NullCanonicalEnergy

/-!
# The canonical pairing for the actual modular orbit

Use the same vacuum-subtracted, point-split insertions for the
full line and the right half. On the coherent domain the full integral
agrees with the boost matrix element to first order. The one-sided
charge localizes its integrand before integration.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

variable {C : Cut}

namespace Core

variable (v : Core) (C : Cut) (ℏ m : ℝ) (z : ℂ) (A t : ℝ)

theorem almost_shift :
    ∀ᵐ p ∂(volume : Measure Plane), ∀ᶠ n in atTop, ∀ q ∈ window (Disk.point p) n,
      ((Disk.region z A).moveBy C t).height q = C.height q +
        residue C ((Disk.region z A).moveBy C t) p := by
  have h : ∀ᵐ y ∂(volume : Measure ℂ), y ∈ Disk.disk z A → y ∈ interior (Disk.disk z A) :=
    (ae_restrict_iff' measurableSet_closedBall).mp (ae_interior z A)
  filter_upwards [Disk.point_preserves.quasiMeasurePreserving.ae h] with p hp
  rw [residue,Disk.moved,add_sub_cancel_left]
  by_cases i : Disk.point p ∈ Disk.disk z A
  · rw [indicator_of_mem i]
    exact inside C z A (hp i) t
  rw [indicator_of_notMem i]
  exact outside C z A i t

end Core

end
end Theory.NullStress
