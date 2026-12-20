import math.FluxSymmetry

/-!
# Leading moments of a small hole at fixed total flux

For every smooth angular test of degree at least two, the response
per unit removed area is minus its value at the limiting center.
This calculation uses only classical planar integrals.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Topology

def missing (f : ℂ → ℂ) (p : ℂ) (s : ℝ) :=
  ∫ z : ℂ in ball 0 1, f (Real.sqrt s • z + spot s p)

def unitMoment (f : ℂ → ℂ) (p : ℂ) (s : ℝ) :=
  (Real.pi*s)⁻¹ • (∫ z, hole s p z • f z)

variable {f : ℂ → ℂ} {q : ℕ} {s : ℝ}

theorem missing_limit (hc : Continuous f) (p : ℂ) :
    Tendsto (missing f p) (𝓝[>] 0) (𝓝 (Real.pi • f p)) := by
  let F (s : ℝ) (z : ℂ) := f (Real.sqrt s • z + spot s p)
  have t : Continuous (fun a : ℝ × ℂ => F a.1 a.2) := by
    unfold F spot outer
    fun_prop
  obtain ⟨C,hC⟩ :=
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_closedBall (0:ℂ) 1)).exists_bound_of_continuousOn t.continuousOn
  rw [← full (f p)]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ => C)
    (.of_forall fun s => (hc.comp (show Continuous (fun z => Real.sqrt s • z + spot s p)
      by fun_prop)).aestronglyMeasurable) ?_
    (integrable_ball (continuous_const (y := C)) _ _) ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0:ℝ) < 1 by norm_num))] with s hs hu
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hC (s,z) ⟨⟨le_of_lt hs,le_of_lt hu⟩,ball_subset_closedBall hz⟩
  exact .of_forall fun z => by
    have c : Continuous (fun s => F s z) := by unfold F spot outer; fun_prop
    simpa only [F,spot,outer,Real.sqrt_zero,zero_smul,add_zero,Real.sqrt_one,
      one_smul,zero_add] using c.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto

theorem split_hole (hc : Continuous f) (p : ℂ) (hs : 0 < s) :
    unitMoment f p s = Real.pi⁻¹ •
      ((1+s) • (s⁻¹ • moving f p s) - missing f p s) := by
  rw [unitMoment,hole]
  simp only [Pi.sub_apply,sub_smul]
  rw [integral_sub (integrable_disk hc _ _) (integrable_disk hc _ _),
    disk_change _ _ (outer_pos hs.le),disk_change _ _ (Real.sqrt_pos.mpr hs),
    outer_sq hs.le,Real.sq_sqrt hs.le]
  change (Real.pi*s)⁻¹ • ((1+s) • moving f p s - s • missing f p s) = _
  rw [mul_inv, mul_smul,smul_sub (s⁻¹),inv_smul_smul₀ hs.ne',smul_comm (s⁻¹) (1+s)]

theorem Angular.moving_limit (a : Angular f q) (h : 2 ≤ q) (hc : ContDiff ℝ 1 f) (p : ℂ) :
    Tendsto (fun s => s⁻¹ • moving f p s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have t := (a.stationary h hc p).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  simpa only [zero_add,a.initial (by omega : 0 < q) p,sub_zero] using t

theorem Angular.puncture (a : Angular f q) (h : 2 ≤ q) (hc : ContDiff ℝ 1 f) (p : ℂ) :
    Tendsto (unitMoment f p) (𝓝[>] 0) (𝓝 (-f p)) := by
  have g : Tendsto (fun s : ℝ => 1+s) (𝓝[>] 0) (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  have t := ((g.smul (a.moving_limit h hc p)).sub
    (missing_limit hc.continuous p)).const_smul Real.pi⁻¹
  rw [smul_zero,zero_sub,smul_neg,inv_smul_smul₀ Real.pi_ne_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (split_hole hc.continuous p hs).symm

end
end Theory.Droplet.Flux
