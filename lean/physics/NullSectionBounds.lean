import math.NullSectionBounds
import physics.NullChargeIdentity
import physics.NullCoherentDomain

/-!
# Section estimates under superposition

The stress of a superposition has cross terms of either sign. Keep
the estimates on arbitrary transverse sets so that the same bounds
apply to the patch and its complement.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

variable {C : Cut} {x : Space C} {ℏ : ℝ}

variable {T R : ℝ → ℂ → ℝ}

theorem on_disk (h : ∀ y, SmoothAt x ℏ y) (m : ℝ) (z : ℂ) (A t : ℝ) :
    (fun p : ℝ × ℂ => generator x (Disk.region z A) ℏ m t p.1 p.2) =ᵐ[volume]
      density z A t (stress x ℏ) := by
  have a : ∀ᵐ y ∂(volume : Measure ℂ), y ∈ Disk.disk z A → y ∈ interior (Disk.disk z A) :=
    (ae_restrict_iff' measurableSet_closedBall).mp (ae_interior z A)
  rw [Measure.volume_eq_prod ℝ ℂ]
  filter_upwards [Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume) |>.ae a] with p hp
  apply generator_eq _ m t (Core.offset z A t p.2) (h p.2)
  by_cases d : p.2 ∈ Disk.disk z A
  · rw [Core.offset,indicator_of_mem d]
    exact inside C z A (hp d) t
  rw [Core.offset,indicator_of_notMem d]
  exact outside C z A d t

end LinearDomain

end
end Theory.NullStress
