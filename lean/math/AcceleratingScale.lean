import math.HorizonCriterion

/-!
# Acceleration alone does not imply a future event horizon
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

theorem unbounded_primitive {s : ℝ} {a F : ℝ → ℝ}
    (ha : ∀ u ∈ Ici s, 0 < a u)
    (hd : ∀ u ∈ Ici s, HasDerivAt F (1/a u) u) (hf : Tendsto F atTop atTop) :
    ¬ FutureHorizon a s := by
  rintro ⟨b,hb⟩
  obtain ⟨t,ht,hle⟩ := ((eventually_ge_atTop s).and
    (hf.eventually (eventually_gt_atTop (b+F s)))).exists
  have ray := on_interval (a := a) (F := F) ht (fun u hu => ha u hu.1)
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt) (fun u hu => hd u hu.1.le)
  exact (not_lt_of_ge (hb ⟨t,ht,ray.1⟩)) (lt_sub_iff_add_lt.mpr hle)

def logScale (t : ℝ) := t * log t

theorem log_speed {t : ℝ} (ht : 1 < t) : HasDerivAt logScale (log t + 1) t := by
  have hp := (zero_lt_one.trans ht).ne'
  simpa [logScale,hp,Pi.mul_def] using! (hasDerivAt_id' t).mul (Real.hasDerivAt_log hp)

theorem log_acceleration {t : ℝ} (ht : 1 < t) :
    0 < logScale t ∧ 0 < deriv logScale t ∧ deriv (deriv logScale) t = 1/t ∧
      0 < deriv (deriv logScale) t := by
  have hp := zero_lt_one.trans ht
  have e : deriv logScale =ᶠ[𝓝 t] fun u => log u + 1 := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (log_speed hu).deriv
  have d : deriv (deriv logScale) t = 1/t := by
    rw [e.deriv_eq]
    simp [one_div]
  rw [(log_speed ht).deriv,d]
  exact ⟨mul_pos hp (log_pos ht), add_pos (log_pos ht) zero_lt_one,rfl,one_div_pos.mpr hp⟩

theorem log_no_horizon {s : ℝ} (hs : 1 < s) :
    ¬FutureHorizon logScale s ∧ ¬IntegrableOn (nullSpeed logScale) (Ioi s) := by
  have ha (u) (hu : u ∈ Ici s) := (log_acceleration (hs.trans_le hu)).1
  have hc : ContinuousOn logScale (Ici s) :=
    fun u hu => (log_speed (hs.trans_le hu)).continuousAt.continuousWithinAt
  have hd (u) (hu : u ∈ Ici s) :
      HasDerivAt (fun v => log (log v)) (1/logScale u) u := by
    have p := hs.trans_le hu
    convert! (Real.hasDerivAt_log (zero_lt_one.trans p).ne').log (log_pos p).ne' using 1
    simp [logScale,div_eq_mul_inv,mul_comm]
  have h := unbounded_primitive ha hd (tendsto_log_atTop.comp tendsto_log_atTop)
  exact ⟨h, fun hi => h ((future_iff ha hc).mpr hi)⟩

end
end Theory.FlatExpansion
