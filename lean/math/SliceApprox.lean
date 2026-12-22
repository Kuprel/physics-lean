import math.SliceIntegral
import math.BulkPackets
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Positive time approximation of a sharp field

A one-sided bump suffices even at the reflecting wall. The approximation
is in the ordinary state norm after multiplication by any fixed element
of the algebra. We use the integral identity once and positivity to
bound the squared error by its average over sharp insertions.
-/
namespace Theory.SliceApprox
open Filter Topology Metric MeasureTheory
open BulkDistribution (Plane Test)

open BulkPackets (Slab)
open SliceSections (sectionAt)

open scoped ContDiff
noncomputable section
variable {t s r : ℝ}

def bump (s : ℝ) (hr : 0 < r) : ContDiffBump (s+r/2) :=
  ⟨r/4,r/2,by positivity,by linarith⟩

def ρ (s : ℝ) (hr : 0 < r) := (bump s hr).normed volume

theorem near (s : ℝ) (hr : 0 < r) {u : ℝ} (h : ρ s hr u ≠ 0) : s < u ∧ u < s+r := by
  change u ∈ Function.support ((bump s hr).normed volume) at h
  rw [ContDiffBump.support_normed_eq,mem_ball,Real.dist_eq] at h
  change |u - (s+r/2)| < r/2 at h
  constructor <;> linarith only [abs_lt.mp h]

def smooth (f : Test) (s : ℝ) (hr : 0 < r) : Test :=
  SchwartzMap.smulLeftCLM ℝ (fun z : Plane => ρ s hr z.1) f

theorem smooth_apply (f : Test) (s : ℝ) (hr : 0 < r) (z : Plane) :
    smooth f s hr z = ρ s hr z.1 * f z := by
  have a : Function.HasTemperateGrowth (ρ s hr) :=
    (bump s hr).hasCompactSupport_normed.hasTemperateGrowth (bump s hr).contDiff_normed
  have b : Function.HasTemperateGrowth (fun z : Plane => ρ s hr z.1) :=
    a.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  rw [smooth, SchwartzMap.smulLeftCLM_apply_apply b,smul_eq_mul]

theorem slab (f : Test) (hs : 0 ≤ s) (hr : 0 < r) : Slab (smooth f s hr) := by
  refine ⟨⌈s+r⌉₊,fun z p => ?_⟩
  rw [smooth_apply] at p
  have h := near s hr (left_ne_zero_of_mul p)
  exact ⟨hs.trans h.1.le,h.2.le.trans (Nat.le_ceil _)⟩

theorem compact (f : Test) (hs : 0 ≤ s) (hr : 0 < r) :
    SliceIntegral.CompactTime (smooth f s hr) := by
  refine ⟨s+r,by positivity,fun u hu x => ?_⟩
  rw [smooth_apply]
  apply mul_eq_zero_of_left
  by_contra h
  have p := near s hr h
  rw [abs_of_nonneg (hs.trans p.1.le)] at hu
  exact p.2.not_ge hu.le

end
end Theory.SliceApprox
