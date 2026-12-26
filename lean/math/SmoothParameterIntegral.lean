import Mathlib
import math.Irreducible

/-!
# Derivatives of a smooth integral over a fixed compact parameter set

Only joint smoothness at points in the product is required. A compact
neighborhood of the base point supplies the dominated derivative bound.
-/
namespace Theory.MaxwellPotential
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

def dx (H : E × T → B) (p : E × T) : E →L[ℝ] B :=
  (fderiv ℝ H p).comp (ContinuousLinearMap.inl ℝ E T)

omit [FiniteDimensional ℝ E] in
theorem dx_smooth {H : E × T → B} {p : E × T} (hh : ContDiffAt ℝ ∞ H p) :
    ContDiffAt ℝ ∞ (dx H) p :=
  (hh.fderiv_right (by simp)).clm_comp contDiffAt_const

omit [FiniteDimensional ℝ E] in
theorem dx_spec {H : E × T → B} {x : E} {t : T} (hh : ContDiffAt ℝ ∞ H (x,t)) :
    HasFDerivAt (fun y => H (y,t)) (dx H (x,t)) x := by
  have hi : HasFDerivAt (fun y => (y,t)) (ContinuousLinearMap.inl ℝ E T) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact (hh.differentiableAt (by simp)).hasFDerivAt.comp x hi

variable [MeasurableSpace T] [OpensMeasurableSpace T] {μ : Measure T}
  [IsFiniteMeasureOnCompacts μ] {U : Set E} {s : Set T} {H : E × T → B}

omit [FiniteDimensional ℝ E] in
theorem slice_int (hs : IsCompact s) {x : E} (hh : ∀ t ∈ s, ContDiffAt ℝ ∞ H (x,t)) :
    IntegrableOn (fun t => H (x,t)) s μ := by
  apply ContinuousOn.integrableOn_compact hs
  exact fun t ht => ((hh t ht).continuousAt.comp
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem under_integral (hu : IsOpen U) (hs : IsCompact s)
    (hh : ∀ x ∈ U, ∀ t ∈ s, ContDiffAt ℝ ∞ H (x,t)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in s, H (y,t) ∂μ) (∫ t in s, dx H (x,t) ∂μ) x := by
  obtain ⟨V,hv,hxv,hvu⟩ := exists_compact_subset hu hx
  have hc : ContinuousOn (dx H) (V ×ˢ s) :=
    fun _ hp => (dx_smooth (hh _ (hvu hp.1) _ hp.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hv.prod hs).exists_bound_of_continuousOn hc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => dx H (y,t)) (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hxv)
    ?_ (slice_int hs (hh x hx)) ?_ ?_ ?_ ?_
  · exact (eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun y hy => (slice_int hs (hh y hy) (μ := μ)).aestronglyMeasurable
  · exact (slice_int hs (fun t ht => dx_smooth (hh x hx t ht)) (μ := μ)).aestronglyMeasurable
  · exact (ae_restrict_mem hs.measurableSet).mono fun t ht y hy => hC (y,t) ⟨hy,ht⟩
  · exact integrableOn_const hs.measure_lt_top.ne
  · exact (ae_restrict_mem hs.measurableSet).mono fun t ht y hy => dx_spec (hh y (hvu hy) t ht)


theorem smooth_integral (hu : IsOpen U) (hs : IsCompact s)
    (hh : ∀ x ∈ U, ∀ t ∈ s, ContDiffAt ℝ ∞ H (x,t)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in s, H (y,t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (under_integral (μ := μ) hu hs hh hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun _ hx => (under_integral (μ := μ) hu hs hh hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (ih (H := dx H) (fun x hx t ht => dx_smooth (hh x hx t ht))).congr
      fun _ hx => (under_integral hu hs hh hx).fderiv


end
end Theory.MaxwellPotential
