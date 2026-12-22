import math.TimeCovariance
import math.TimeLocality
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Separability of the vacuum sector

The sharp spatial profiles have separable norm topology by truncation.
All word vectors lie in the closed span of a countable union of
continuous images of separable spaces. No separability assumption on
the ambient transfer representation is required.
-/
namespace Theory.TimeSeparable
open Filter Topology TopologicalSpace Set MeasureTheory
open BulkDistribution (Test Plane)
open SectionDecay (Profiles Tests)
open SliceMaps (Spatial restrict)

open SharpAnalytic (tube)
open scoped InnerProductSpace
noncomputable section

def supported (n : ℕ) : Set Spatial := {g | ∀ x : ℝ, n < |x| → g.val x = 0}

abbrev segment (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ)

def read (n : ℕ) (g : supported n) : C(segment n,ℝ) :=
  ⟨fun x => g.val.val x.val,g.val.val.continuous.comp continuous_subtype_val⟩

theorem small (n : ℕ) : IsSeparable (supported n) := by
  have e : Isometry (read n) := by
    refine isometry_iff_dist_eq.mpr fun g h => ?_
    change dist (read n g) (read n h) = dist g.val.val h.val.val
    apply le_antisymm
    · exact (ContinuousMap.dist_le dist_nonneg).mpr fun x =>
        (BoundedContinuousFunction.dist_le dist_nonneg).mp le_rfl x.val
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
    by_cases a : |x| ≤ n
    · exact (ContinuousMap.dist_le (f := read n g) (g := read n h) dist_nonneg).mp le_rfl
        ⟨x,abs_le.mp a⟩
    rw [g.property x (not_le.mp a),h.property x (not_le.mp a),dist_self]
    exact dist_nonneg
  let _ := e.isEmbedding.separableSpace
  exact IsSeparable.of_subtype _

theorem spatial : SeparableSpace Spatial := by
  have e : Dense (⋃ n, supported n) := by
    intro g
    let f := SliceMaps.choose g
    have d : Tendsto (fun n => restrict 0 (PlaneFocus.truncate f n)) atTop (𝓝 g) := by
      have a : restrict 0 f = g := Subtype.ext (SliceMaps.section_choose g)
      conv_rhs => rw [← a]
      exact (SliceMaps.continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds (PlaneFocus.tendsto f))
    refine mem_closure_of_tendsto d (Eventually.of_forall fun n => ?_)
    obtain ⟨R,p⟩ := (PlaneFocus.compact f n).isCompact.isBounded.subset_closedBall (0:Plane)
    obtain ⟨m,a⟩ := exists_nat_gt R
    refine mem_iUnion.mpr ⟨m,fun x b => ?_⟩
    rw [SliceMaps.restrict_apply,SliceSections.apply]
    have h : PlaneFocus.truncate f n (0,x) = 0 := by
      by_contra c
      have u := p (subset_tsupport _ (show (0,x) ∈ Function.support ⇑(PlaneFocus.truncate f n)
        from c))
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] at u
      exact (a.trans b).not_ge ((le_max_right _ _).trans u)
    rw [h,mul_zero]
  exact e.isSeparable_iff.mp (.iUnion small)

end
end Theory.TimeSeparable
