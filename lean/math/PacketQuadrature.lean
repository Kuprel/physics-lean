import Mathlib
import math.Irreducible

/-!
# Positive finite quadrature for packet integrals

A simple map assigns each point of the probability space to a node.
The weights are the masses of its fibres. Pointwise convergence almost
everywhere suffices, even if the evaluation time varies with the rule.
-/
namespace Theory.PacketQuadrature
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

variable {Y E : Type} [MeasurableSpace Y] (μ : Measure Y) (P : SimpleFunc Y Y)

def weight (y : P.range) := μ.real (P ⁻¹' {y.val})

theorem positive (y : P.range) : 0 ≤ weight μ P y := measureReal_nonneg

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exact_sum (f : Y → E) :
    ∑ y : P.range, weight μ P y • f y.val = ∫ y, f (P y) ∂μ := by
  classical
  let g (i : P.range) := (P ⁻¹' {i.val}).indicator fun _ => f i.val
  have h : ∀ y, f (P y) = ∑ i, g i y := by
    intro y
    rw [Finset.sum_eq_single (⟨P y,P.mem_range_self y⟩ : P.range)]
    · exact (Set.indicator_of_mem (show y ∈ P ⁻¹' {P y} from rfl) (fun _ => f (P y))).symm
    · intro j _ e
      exact Set.indicator_of_notMem (fun w => e (Subtype.ext (Eq.symm w))) (fun _ => f j.val)
    · simp
  simp_rw [h]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      (integral_indicator_const (f i.val) (P.measurableSet_fiber i.val)).symm
  exact fun i _ => (integrable_const _).indicator (P.measurableSet_fiber _)

theorem normalized : ∑ y, weight μ P y = 1 := by
  simpa using exact_sum μ P (fun _ => (1 : ℝ))

variable [MetricSpace Y] [BorelSpace Y] [CompactSpace Y]

include μ in
theorem refinements :
    ∃ R : ℕ → SimpleFunc Y Y, ∀ y, Tendsto (fun n => R n y) atTop (𝓝 y) := by
  obtain ⟨b⟩ := nonempty_of_isProbabilityMeasure μ
  exact ⟨SimpleFunc.approxOn id measurable_id univ b (mem_univ _),
    fun y => SimpleFunc.tendsto_approxOn (f := id) measurable_id (mem_univ b)
      (x := y) (subset_closure (mem_univ _))⟩

omit [BorelSpace Y] in
theorem joint {R : ℕ → SimpleFunc Y Y}
    (a : ∀ᵐ y ∂μ, Tendsto (fun n => R n y) atTop (𝓝 y))
    {f : ℝ → Y → E} (c : Continuous (fun z : ℝ × Y => f z.1 z.2)) (t : ℝ) :
    Tendsto (fun z : ℕ × ℝ => ∑ i : (R z.1).range, weight μ (R z.1) i • f z.2 i.val)
      (atTop ×ˢ 𝓝 t) (𝓝 (∫ y, f t y ∂μ)) := by
  simp_rw [exact_sum]
  obtain ⟨C,b⟩ := ( (isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_univ (X := Y)) ).exists_bound_of_continuousOn c.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · refine Eventually.of_forall fun z => ?_
    exact ((R z.1).map (f z.2)).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [tendsto_snd.eventually (Icc_mem_nhds (show t-1 < t by linarith)
       (show t < t+1 by linarith))] with z hz
    exact Eventually.of_forall fun y => b (z.2,R z.1 y) ⟨hz,mem_univ _⟩
  · exact integrable_const _
  · filter_upwards [a] with y hy
    exact (c.tendsto (t,y)).comp (tendsto_snd.prodMk_nhds (hy.comp tendsto_fst))

end
end Theory.PacketQuadrature
