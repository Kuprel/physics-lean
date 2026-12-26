import Mathlib
import math.Irreducible

/-!
# From a relative spectral comparison to a logarithmic slope

The estimate is uniform in the gap. In particular the dimensionless
gap can shrink or grow with the mass.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

theorem log_low {x t : ℝ} (p : 0 < x) (k : 0 < t) (b : t ≤ 1) :
    t*log (1+x) ≤ log (1+t*x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+x ∈ Ioi (0:ℝ) from by show 0 < 1+x; positivity)
    (show (1:ℝ) ∈ Ioi (0:ℝ) from by simp)
    k.le (sub_nonneg.mpr b) (show t+(1-t)=1 by ring)
  simpa only [smul_eq_mul,log_one,mul_zero,add_zero,
    show t*(1+x)+(1-t)*1=1+t*x by ring] using h

theorem log_factors {x t : ℝ} (p : 0 < x) (k : 0 < t) :
    min 1 t ≤ log (1+t*x)/log (1+x) ∧ log (1+t*x)/log (1+x) ≤ max 1 t := by
  have a := log_pos (show 1 < 1+x by linarith)
  rw [le_div_iff₀ a,div_le_iff₀ a]
  rcases le_total t 1 with b|b
  · rw [min_eq_right b,max_eq_left b,one_mul]
    exact ⟨log_low p k b,log_le_log (by positivity)
      (add_le_add_right (mul_le_of_le_one_left p.le b) _)⟩
  rw [min_eq_left b,max_eq_right b,one_mul]
  refine ⟨log_le_log (by positivity)
    (add_le_add_right (le_mul_of_one_le_left p.le b) _),?_⟩
  have h := log_low (mul_pos k p) (inv_pos.mpr k) (inv_le_one_of_one_le₀ b)
  rw [inv_mul_cancel_left₀ k.ne'] at h
  exact (inv_mul_le_iff₀ k).mp h

theorem stable {u t : ℕ → ℝ} (p : ∀ n, 0 < u n) (s : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun n => log (1+t n*(exp (u n)-1))/u n) atTop (𝓝 1) := by
  have h : ∀ᶠ n in atTop, min 1 (t n) ≤ log (1+t n*(exp (u n)-1))/u n ∧
      log (1+t n*(exp (u n)-1))/u n ≤ max 1 (t n) := by
    filter_upwards [s.eventually (eventually_gt_nhds zero_lt_one)] with n k
    have b := log_factors (sub_pos.mpr (one_lt_exp_iff.mpr (p n))) k
    rwa [add_sub_cancel,log_exp] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (h.mono fun _ v => v.1) (h.mono fun _ v => v.2)
  · simpa only [min_self] using (tendsto_const_nhds (x:=(1:ℝ))).min s
  simpa only [max_self] using (tendsto_const_nhds (x:=(1:ℝ))).max s

end
end Theory.EventGeometry.Entropy
