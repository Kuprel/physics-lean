import FromAxioms.NullModularProbe
import FromAxioms.PatchQNEC

/-!
# The right canonical generator and its flux

Localize the scalar symplectic pairing to the right of the cut and
subtract the vacuum. Differentiate the modular orbit before integrating.
The boundary circle has zero area. The complement gives the same
contribution at every displacement, and the disk gives the first
moment of the vacuum-subtracted null stress.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open Metric CutEntropy

variable {C : Cut} {x : Space C} {ℏ : ℝ}

/-- The right Noether form on a transverse region with lower endpoint b.
The time evolution is the vacuum modular group about the entire cut. -/
def part (x : Space C) (ℏ m : ℝ) (B : Region) (t : ℝ) (R : Set ℂ) (b : ℝ) :=
  (1/ℏ) * ∫ u in Ioi b, ∫ y in R, generator x B ℏ m t u y

def right (x : Space C) (ℏ m : ℝ) (z : ℂ) (A t : ℝ) :=
  part x ℏ m (Disk.region z A) t (Disk.disk z A)ᶜ 0 +
    part x ℏ m (Disk.region z A) t (Disk.disk z A) t

def fixed (x : Space C) (ℏ m : ℝ) (z : ℂ) (A : ℝ) :=
  part x ℏ m (Disk.region z A) 0 (Disk.disk z A)ᶜ 0

def flux (x : Space C) (ℏ : ℝ) (z : ℂ) (A u : ℝ) :=
  ∫ y in Disk.disk z A, stress x ℏ u y

theorem ae_interior (z : ℂ) (A : ℝ) :
    ∀ᵐ y ∂volume.restrict (Disk.disk z A), y ∈ interior (Disk.disk z A) := by
  have e : ∀ᵐ y ∂(volume : Measure ℂ), y ∉ sphere z (Disk.radius A) :=
    ae_iff.mpr (by simp only [not_not]; exact Measure.addHaar_sphere volume z (Disk.radius A))
  apply (ae_restrict_iff' measurableSet_closedBall).mpr
  filter_upwards [e] with y hy h
  exact ball_subset_interior_closedBall (mem_ball.mpr
    (lt_of_le_of_ne (mem_closedBall.mp h) (mt mem_sphere.mpr hy)))

theorem exterior (h : ∀ᵐ z, SmoothAt x ℏ z) (m : ℝ) (z : ℂ) (A t : ℝ) :
    part x ℏ m (Disk.region z A) t (Disk.disk z A)ᶜ 0 = fixed x ℏ m z A := by
  unfold fixed part
  refine congrArg (fun r : ℝ => 1/ℏ * r) ?_
  refine integral_congr_ae (ae_of_all _ fun u => integral_congr_ae ?_)
  apply (ae_restrict_iff' (show MeasurableSet (Disk.disk z A)ᶜ from
    measurableSet_closedBall.compl)).mpr
  filter_upwards [h] with y hy k
  exact (generator_eq _ m t 0 hy (outside C z A k t) u).trans
    (generator_eq _ m 0 0 hy (outside C z A k 0) u).symm

theorem section_eq (h : ∀ᵐ z, SmoothAt x ℏ z) (m : ℝ) (z : ℂ) (A t u : ℝ) :
    (∫ y in Disk.disk z A, generator x (Disk.region z A) ℏ m t u y) =
      2*π*((u-t) * flux x ℏ z A u) := by
  rw [flux,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h,ae_interior z A] with y hy k
  exact generator_eq _ m t t hy (inside C z A k t) u

theorem flux_formula (h : ∀ᵐ z, SmoothAt x ℏ z) (m : ℝ) (z : ℂ) (A t : ℝ) :
    right x ℏ m z A t = modularEnergy ℏ (fixed x ℏ m z A) (flux x ℏ z A) t := by
  rw [right,exterior h,part,modularEnergy]
  simp_rw [section_eq h]
  rw [integral_const_mul]
  ring

end
end FromAxioms.NullStress
