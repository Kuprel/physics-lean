import Mathlib
import math.Irreducible

/-!
# Remainders for local coordinate expansions

Bound derivatives on the ball of radius ‖x‖ before using the segment
estimate. The constants are uniform in the direction of approach.
-/

namespace Theory.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics
open scoped ContDiff
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem along (v : V) (t : ℝ) : HasDerivAt (fun r : ℝ => r • v) v t := by
  simpa using (hasDerivAt_id' t).smul_const v

theorem quadratic {f : V → W} (hf : ContDiffAt ℝ 2 f 0) :
    (fun x => f x - f 0 - fderiv ℝ f 0 x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right le_rfl
  obtain ⟨C,hC,hh⟩ := (hd.differentiableAt one_ne_zero).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by decide)).and hh.bound)
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:V) hδ] with x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  have he (y) (hy : y ∈ Metric.closedBall (0:V) ‖x‖) := hb (lt_of_le_of_lt hy hx)
  have h (y) (hy : y ∈ Metric.closedBall (0:V) ‖x‖) :
      ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ C * ‖x‖ := by
    simpa using (he y hy).2.trans (mul_le_mul_of_nonneg_left
      (show ‖y - 0‖ ≤ ‖x‖ from dist_eq_norm y 0 ▸ hy) hC.le)
  have hu := (convex_closedBall (0:V) ‖x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (he y hy).1.differentiableAt (by decide)) h
    (Metric.mem_closedBall_self (norm_nonneg _)) (show x ∈ Metric.closedBall 0 ‖x‖ by simp)
  simpa [sq,mul_assoc] using hu

theorem cubic {f : V → W} (hf : ContDiffAt ℝ 3 f 0) :
    (fun x => f x - f 0 - fderiv ℝ f 0 x -
      (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) 0 x x) =O[𝓝 0] (fun x => ‖x‖^3) := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) 0 := hf.fderiv_right le_rfl
  obtain ⟨C,hC,hh⟩ := (quadratic hd).exists_pos
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by decide)).and hh.bound)
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:V) hδ] with x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  have ht (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have he (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :=
    hb (y := t • x) (by rw [dist_zero_right]; exact (ht t h).trans_lt hx)
  let H := fderiv ℝ (fderiv ℝ f) 0
  let r (t : ℝ) := f (t • x) - t • fderiv ℝ f 0 x - (t^2/2) • H x x
  let dr (t : ℝ) := (fderiv ℝ f (t • x) - fderiv ℝ f 0 - H (t • x)) x
  have dh (t) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt r (dr t) t := by
    have hq : HasDerivAt (fun a : ℝ => a^2/2) t t := by
      have hw := ((hasDerivAt_id' t).pow 2).div_const 2
      simpa using hw
    have ha := ((he t h).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (along x t)
    simp only [dr,sub_apply,map_smul,smul_apply]
    exact (ha.sub (along _ _)).sub (hq.smul_const _)
  have db (t) (h : t ∈ Set.Ico (0:ℝ) 1) : ‖dr t‖ ≤ C * ‖x‖^3 := by
    have hh' : t ∈ Set.Icc (0:ℝ) 1 := ⟨h.1,h.2.le⟩
    have hd' := (he t hh').2
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hd'
    refine (ContinuousLinearMap.le_of_opNorm_le _ hd' x).trans ?_
    rw [mul_assoc,pow_succ ‖x‖ 2]
    gcongr
    exact ht t hh'
  have hu := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t h => (dh t h).hasDerivWithinAt) db
  simp only [r,one_smul,one_pow,zero_smul,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at hu
  rw [Real.norm_of_nonneg (by positivity)]
  convert hu using 2
  abel


end
end Theory.NormalCoordinates
