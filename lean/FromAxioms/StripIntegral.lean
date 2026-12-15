import FromAxioms.ModularStrip

/-!
# Integrating through the KMS strip

An integrable majorant controls the interior derivatives by Cauchy's
estimate. In particular we need no bound on derivatives at either edge.
-/

namespace FromAxioms.StripIntegral
noncomputable section
open ModularStrip Complex MeasureTheory Filter Topology Set Metric

variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    {μ : Measure P} {F : P → ℂ → ℂ} {B : P → ℝ}

theorem regular (hc : Continuous (Function.uncurry F))
    (hd : ∀ᵐ p ∂μ, DifferentiableOn ℂ (F p) inside)
    (hb : Integrable B μ) (he : ∀ᵐ p ∂μ, ∀ z ∈ strip, ‖F p z‖ ≤ B p) :
    Regular (fun z => ∫ p, F p z ∂μ) := by
  have hm (z : ℂ) : AEStronglyMeasurable (fun p => F p z) μ :=
    (hc.comp (continuous_id.prodMk (continuous_const (y := z)))).aestronglyMeasurable
  have cont (p : P) : Continuous (F p) := hc.comp (continuous_const.prodMk continuous_id)
  have bd (z : ℂ) (hz : z ∈ strip) := he.mono fun _ h => h z hz
  refine ⟨⟨?_,?_⟩,∫ p, B p ∂μ,fun z hz => norm_integral_le_of_norm_le hb (bd z hz)⟩
  · intro z hz
    obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hz)
    have hr := half_pos hR
    have hs : ball z (R/2) ⊆ inside := fun w hw =>
      hsub ((mem_ball.mp hw).trans (half_lt_self hR)).le
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w p => F p w) (F' := fun w p => deriv (F p) w)
      (ball_mem_nhds z hr) (Eventually.of_forall hm) (hb.mono' (hm z) (bd z (subset hz)))
      ((measurable_deriv_with_param hc).comp measurable_prodMk_right).aestronglyMeasurable
      (by
        filter_upwards [hd,he] with p hp h w hw
        refine norm_deriv_le_of_forall_mem_sphere_norm_le hr
          ⟨hp.mono ?_,(cont p).continuousOn⟩ (fun u hu => h u (subset (hsub ?_)))
        · intro u hu
          exact hsub (mem_closedBall.mpr ((dist_triangle u w z).trans
            (by linarith [mem_ball.mp hw,mem_ball.mp hu])))
        exact mem_closedBall.mpr ((dist_triangle u w z).trans
          (by linarith [mem_ball.mp hw,mem_sphere.mp hu])))
      (hb.div_const (R/2)) (by
        filter_upwards [hd] with p hp w hw
        exact (hp.differentiableAt (opened.mem_nhds (hs hw))).hasDerivAt)
    exact hder.2.differentiableAt.differentiableWithinAt
  rw [cl]
  exact continuousOn_of_dominated (fun z _ => hm z) bd hb
    (ae_of_all _ fun p => (cont p).continuousOn)

end
end FromAxioms.StripIntegral
