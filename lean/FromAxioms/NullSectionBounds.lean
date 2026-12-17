import FromAxioms.NullCoherentDomain
import FromAxioms.NullChargeIdentity

/-!
# Section estimates under superposition

The stress of a superposition has cross terms of either sign. Keep
the estimates on arbitrary transverse sets so that the same bounds
apply to the patch and its complement.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

variable {C : Cut} {x : Space C} {ℏ : ℝ}

variable {T R : ℝ → ℂ → ℝ}

theorem Bounds.add (h : Bounds T) (k : Bounds R) :
    Bounds (fun u z => T u z + R u z) := by
  refine ⟨h.cont.add k.cont,fun S => ?_⟩
  obtain ⟨a,b,c,d⟩ := h.slices S
  obtain ⟨e,f,g,i⟩ := k.slices S
  refine ⟨fun u => (a u).add (e u),?_⟩
  simp_rw [fun u => integral_add (a u) (e u),mul_add]
  exact ⟨b.add f,c.add g,d.add i⟩

theorem Bounds.mul (h : Bounds T) (r : ℝ) :
    Bounds (fun u z => r * T u z) := by
  refine ⟨continuous_const.mul h.cont,fun S => ?_⟩
  obtain ⟨a,b,c,d⟩ := h.slices S
  refine ⟨fun u => (a u).const_mul r,?_⟩
  simp_rw [integral_const_mul]
  refine ⟨continuous_const.mul b,c.const_mul r,?_⟩
  simpa only [mul_left_comm r] using d.const_mul r

def density (z : ℂ) (A t : ℝ) (T : ℝ → ℂ → ℝ) (p : ℝ × ℂ) :=
  2*π*((p.1-Core.offset z A t p.2) * T p.1 p.2)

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
end FromAxioms.NullStress
