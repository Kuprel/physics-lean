import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Analytic dependence under a Bochner integral

The argument of WilsonFrequency.analytic_integral works for vector
integrals too. A local majorant on the values gives one for the derivative
on a smaller disk by the Cauchy estimate.
-/
namespace Theory.VectorIntegral
open Complex MeasureTheory Filter Topology

open Metric in
/-- Holomorphy of a parameter integral with a single local majorant.
Only the values on the given neighborhood must be measurable. -/
theorem analytic_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → E} {z : ℂ} {S : Set ℂ} {B : X → ℝ} (hs : S ∈ 𝓝 z)
    (hm : ∀ w ∈ S, AEStronglyMeasurable (F w) μ)
    (hd : ∀ x, ∀ w ∈ S, DifferentiableAt ℂ (fun u => F u x) w)
    (hi : Integrable B μ) (hb : ∀ x, ∀ w ∈ S, ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) z := by
  classical
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have hz := mem_of_mem_nhds hs
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun w => F w x) z) μ := by
    let q (t : ℂ) (x : X) := if z+t ∈ S then t⁻¹ • (F (z+t) x - F z x) else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] 0) (f := q)
      (fun t => ?_) (Eventually.of_forall fun x => ?_)
    · by_cases a : z+t ∈ S
      · simp only [q,ite_eq_left a]
        exact ((hm _ a).sub (hm z hz)).const_smul (t⁻¹ : ℂ)
      · simp only [q,ite_eq_right a]
        exact aestronglyMeasurable_const
    · apply (hd x z hz).hasDerivAt.tendsto_slope_zero.congr'
      have h : Tendsto (fun t => z+t) (𝓝[≠] (0:ℂ)) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).add
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0))
      filter_upwards [h hs] with t ht
      exact (ite_eq_left ht).symm
  have hr := half_pos hR
  have cover (w : ℂ) (hw : w ∈ ball z (R/2)) : closedBall w (R/2) ⊆ S := by
    intro u hu
    exact hsub (mem_closedBall.mpr ((dist_triangle u w z).trans
      (by linarith [mem_ball.mp hw,mem_closedBall.mp hu])))
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun w x => deriv (fun u => F u x) w) (ball_mem_nhds z hr)
    (by filter_upwards [hs] with w hw using hm w hw)
    (hi.mono' (hm z hz) (Eventually.of_forall fun x => hb x z hz)) hmeas
    (by
      refine Eventually.of_forall fun x w hw => ?_
      have c : ∀ u ∈ closedBall w (R/2), DifferentiableAt ℂ (fun u => F u x) u :=
        fun u hu => hd x u (cover w hw hu)
      exact norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ⟨fun u hu => (c u (ball_subset_closedBall hu)).differentiableWithinAt,
         fun u hu => (c u (closure_ball_subset_closedBall hu)).continuousAt.continuousWithinAt⟩
        (fun u hu => hb x u (cover w hw (sphere_subset_closedBall hu))))
    (hi.div_const (R/2)) (Eventually.of_forall fun x w hw =>
      (hd x w (cover w hw (mem_closedBall_self hr.le))).hasDerivAt)
  exact d.2.differentiableAt

end Theory.VectorIntegral
