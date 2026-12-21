import math.QuadraticSamples

/-!
# A second-order vector difference from positive times

Only the orbit derivative and its derivative at the initial time are
used. No assertion of operator-norm differentiability is necessary.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

def secant (v : ℝ → K) (w : K) (r : ℝ) : K := (r^2)⁻¹ • (v r-v 0-r • w)

theorem second_limit {v d : ℝ → K} {z : K}
    (g : ∀ r, HasDerivAt v (d r) r) (h : HasDerivAt d z 0) :
    Tendsto (fun n => secant v (d 0) (angle n)) atTop (𝓝 ((2:ℝ)⁻¹ • z)) := by
  let b := (2:ℝ)⁻¹ • z
  let f := fun r => v r - v 0 - r • d 0 - r^2 • b
  have a : f 0 = 0 := by simp [f]
  have t : Tendsto angle atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have m (r : ℝ) : HasDerivAt f (d r-d 0-r • z) r := by
    have p : HasDerivAt (fun s : ℝ => s^2 • b) (r • z) r := by
      apply (((hasDerivAt_id' r).pow 2).smul_const b).congr_deriv
      rw [show b = (2:ℝ)⁻¹ • z from rfl,smul_smul]
      congr 1
      norm_num
      ring
    simpa only [Pi.sub_def,one_smul] using
      (((g r).sub_const (v 0)).sub ((hasDerivAt_id' r).smul_const (d 0))).sub p
  apply Metric.tendsto_nhds.mpr
  intro ε e
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at h
  obtain ⟨δ,q,u⟩ := Metric.mem_nhds_iff.mp (h (half_pos e))
  filter_upwards [t.eventually (gt_mem_nhds q)] with n hn
  let r := angle n
  have hr : 0 < r := by unfold r angle; positivity
  have p (s : ℝ) (hs : s ∈ Icc 0 r) : ‖d s - d 0 - s • z‖ ≤ ε/2*r := by
    have k : s ∈ ball (0:ℝ) δ := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact hs.2.trans_lt hn
    have c := u k
    simp only [Set.mem_ofPred_eq,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at c
    exact c.trans (mul_le_mul_of_nonneg_left hs.2 (half_pos e).le)
  have j := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (m s).hasDerivWithinAt) p (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  rw [a,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_pos hr] at j
  have l : secant v (d 0) r - b = (r^2)⁻¹ • f r := by
    dsimp only [secant,f]
    rw [smul_sub (r^2)⁻¹ _ (r^2 • b),inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
  change dist (secant v (d 0) r) b < ε
  rw [dist_eq_norm,l,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀
    (by positivity)]
  exact j.trans_lt (by nlinarith [mul_pos (half_pos e) (pow_pos hr 2)])

end
end Theory.QuadraticWords
