import math.ScatteringLimit

/-!
# Stability of the interaction-picture evolution

A uniform perturbation of a bounded time-dependent potential on
the pulse interval gives a norm estimate for the full solution.
The currents and the resulting operators may be complex.
-/
namespace Theory.ScatteringResponse
noncomputable section
set_option autoImplicit false
open Set SchrodingerMath SchrodingerMath.Series Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (F : Stone.Flow H) {V W : ℝ → H →L[ℂ] H} {C D δ a b : ℝ}

theorem pulse_sub (V W : ℝ → H →L[ℂ] H) (t : ℝ) :
    pulse F (V-W) t = pulse F V t - pulse F W t := by
  ext x
  simp [pulse_apply,map_sub,smul_sub]

theorem drive_error (x y : H) {t : ℝ} (hv : ‖V t‖ ≤ C) (hd : ‖V t - W t‖ ≤ δ)
    (hy : ‖y‖ ≤ D) (hn : 0 ≤ δ) :
    ‖pulse F V t x - pulse F W t y‖ ≤ C * ‖x-y‖ + δ * D := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pulse F V t y) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact (pulse F V t).le_of_opNorm_le ((pulse_bound _ _ _).trans hv) _
  · rw [← sub_apply,← pulse_sub]
    exact ((pulse F (V-W) t).le_of_opNorm_le ((pulse_bound _ _ _).trans hd) _).trans
      (mul_le_mul_of_nonneg_left hy hn)

variable [CompleteSpace H]

theorem compare_solutions (x : H) (hv : Regular V) (hw : Regular W) (ha : a ≤ b)
    (hn : 0 ≤ δ) (hc : ∀ t ∈ Icc a b, ‖V t‖ ≤ C)
    (hd : ∀ t ∈ Icc a b, ‖V t-W t‖ ≤ δ)
    (hy : ∀ t ∈ Icc a b, ‖solution (pulse F W) a x t‖ ≤ D) :
    ‖solution (pulse F V) a x b - solution (pulse F W) a x b‖ ≤
      gronwallBound 0 C (δ*D) (b-a) := by
  let f t := solution (pulse F V) a x t - solution (pulse F W) a x t
  let g t := pulse F V t (solution (pulse F V) a x t) - pulse F W t (solution (pulse F W) a x t)
  have hg (t : ℝ) : HasDerivAt f (g t) t :=
    (rate a x (regular F V hv) t).sub (rate a x (regular F W hw) t)
  have h0 : ‖f a‖ ≤ 0 := by simp [f,initial _ _ (regular F V hv),initial _ _ (regular F W hw)]
  have h (t : ℝ) (ht : t ∈ Ico a b) : ‖g t‖ ≤ C * ‖f t‖ + δ*D :=
    drive_error F _ _ (hc t (Ico_subset_Icc_self ht)) (hd t (Ico_subset_Icc_self ht))
      (hy t (Ico_subset_Icc_self ht)) hn
  exact norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    h0 h b (right_mem_Icc.mpr ha)

theorem solution_limit (x : H) {A : ℕ → ℝ → H →L[ℂ] H}
    (hw : Regular W) (hv : ∀ n, Regular (A n)) (ha : a ≤ b)
    (h : TendstoUniformlyOn A W atTop (Icc a b)) :
    Tendsto (fun n => solution (pulse F (A n)) a x b) atTop (𝓝 (solution (pulse F W) a x b)) := by
  obtain ⟨C,_,hc⟩ := hw.bounded (isCompact_Icc (a := a) (b := b))
  have e : Continuous (solution (pulse F W) a x) :=
    continuous_iff_continuousAt.mpr fun t => (rate a x (regular F W hw) t).continuousAt
  obtain ⟨D,hy⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn e.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have m : Tendsto (fun r => gronwallBound 0 (1+C) (r*D) (b-a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have z := (gronwallBound_continuous_ε 0 (1+C) (b-a)).comp (continuous_id.mul_const D)
    simpa [gronwallBound_ε0_δ0,Function.comp_def] using (z.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨δ,hδ,r⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (m.eventually (gt_mem_nhds hε))).exists
  filter_upwards [h 1 one_pos,h δ hδ] with n f g
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (compare_solutions F x (hv n) hw ha hδ.le ?_ ?_ hy) r
  · intro t ht
    have u := f t ht
    rw [dist_comm,dist_eq_norm] at u
    exact (norm_le_norm_sub_add (A n t) (W t)).trans (add_le_add u.le (hc t ht))
  intro t ht
  simpa only [← dist_eq_norm,dist_comm] using (g t ht).le

end
end Theory.ScatteringResponse
