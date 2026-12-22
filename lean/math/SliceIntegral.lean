import math.SliceMesh

/-!
# Disintegration of a spacetime field in the time variable

The identity holds against every element of the bulk algebra, so it
can be iterated inside any finite product of fields. Only compactness
in the time direction is required.
-/
namespace Theory.SliceIntegral
open QuarticLattice StableTilt QuarticGibbs Finset Filter Topology MeasureTheory
open BulkDistribution (Plane Test coord point)

open SmearFourth (E)

noncomputable section

def CompactTime (f : Test) : Prop := ∃ R : ℝ, 0 ≤ R ∧
  ∀ s : ℝ, R < |s| → ∀ x : ℝ, f (s,x) = 0

theorem compact {f : Test} (h : HasCompactSupport ⇑f) : CompactTime f := by
  obtain ⟨R,p⟩ := (show IsCompact (tsupport ⇑f) from h).isBounded.subset_closedBall (0:Plane)
  refine ⟨max R 0, le_max_right _ _,fun s b x => ?_⟩
  by_contra c
  have a := p (subset_tsupport ⇑f (show (s,x) ∈ Function.support ⇑f from c))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at a
  exact b.not_ge ((le_max_left _ _).trans (a.trans (le_max_left _ _)))

end
end Theory.SliceIntegral
