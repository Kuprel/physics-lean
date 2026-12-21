import math.MassContinuous

/-!
# Continuity of the shell coefficient near the first mass

For all masses near the endpoint at once we can approximate the
threshold coefficient from above. The argument also applies to
a continuous spectrum starting at zero.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassProfile

variable {F L : ℝ → ℝ} {μ : Measure ℝ} {m x t s a b : ℝ}

theorem compare_density (p : 0 ≤ m) (u : m ≤ a) (v : s ≤ t) {r : ℝ} (h : 0 ≤ r) :
    density m s r ≤ density a t r := by
  rw [density,density,abs_of_nonneg p,abs_of_nonneg (p.trans u)]
  gcongr

theorem compare_profile (p : 0 ≤ m) (u : m ≤ a) (v : s ≤ t) (q : t ≤ 1) :
    profile m s ≤ profile a t := by
  apply integral_mono_ae (MassProfile.integrable m (v.trans q)) (MassProfile.integrable a q)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
  exact compare_density p u v (mem_Ioi.mp h).le

theorem near (p : 0 ≤ m) :
    Tendsto (fun n => profile (m+step n) (step n)) atTop (𝓝 (profile m 0)) := by
  have h : Tendsto step atTop (𝓝 0) := tendsto_inv_atTop_zero.comp late_sample
  refine tendsto_integral_of_dominated_convergence
    (F:=fun n => density (m+step n) (step n)) (density (m+1) 1)
    (fun n => (MassProfile.integrable _ (step_le n)).aestronglyMeasurable)
    (MassProfile.integrable _ le_rfl) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r q
    rw [Real.norm_of_nonneg (density_nonneg _ _ _)]
    exact compare_density (add_nonneg p (step_pos n).le) (by gcongr; exact step_le n)
      (step_le n) (mem_Ioi.mp q).le
  filter_upwards with r
  have c : Continuous (fun s => density (m+s) s r) := by unfold density; fun_prop
  simpa only [Function.comp_def,add_zero] using (c.tendsto 0).comp h

theorem near_below (p : 0 ≤ m) (w : profile m 0 < b) :
    ∃ x s, m < x ∧ 0 < s ∧ s ≤ 1 ∧ profile x s < b := by
  obtain ⟨n,h⟩ := ((near p).eventually (gt_mem_nhds w)).exists
  exact ⟨m+step n,step n,lt_add_of_pos_right _ (step_pos n),step_pos n,step_le n,h⟩

end
end Theory.MassUV
