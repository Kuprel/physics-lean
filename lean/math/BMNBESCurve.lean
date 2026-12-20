import math.BMNBESIncreasing
import math.BMNBESStringLimit

/-!
# The leading phase weight takes every value strictly between zero and one exactly once
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

theorem curve_cont : Continuous curve := continuous_const.mul (divided_cont _)
theorem curve_zero : curve 0 = 0 := by simp [curve,divided]

theorem curve_weak : Tendsto (fun h => curve h/h^2) (𝓝[>] 0) (𝓝 (4*zetaSum 3)) := by
  have t := weak_limit.const_mul 2
  rw [show 2*(2*zetaSum 3) = 4*zetaSum 3 by ring] at t
  apply t.congr
  intro h
  change 2*(coeff h 1 0/h^3) = 2*(coeff h 1 0/h)/h^2
  ring

theorem curve_strong : Tendsto curve atTop (𝓝 1) := by
  have t := (adjacent_limit (by decide : 0 < 1) 0).const_mul 2
  rw [show 2*adjacent 1 0 = 1 by norm_num [adjacent]] at t
  exact t

theorem curve_pos {h : ℝ} (hh : 0 < h) : 0 < curve h := by
  have p : 0 < h/2 := by positivity
  have t : Tendsto curve (𝓝[>] 0) (𝓝 0) := by
    simpa only [curve_zero] using (curve_cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply lt_of_le_of_lt (b := curve (h/2)) _ (curve_strict p hh (by linarith))
  apply le_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with x a b
  exact (curve_strict a p b).le

theorem curve_lt {h : ℝ} (hh : 0 < h) : curve h < 1 := by
  have p : 0 < h+1 := by positivity
  apply lt_of_lt_of_le (curve_strict hh p (lt_add_one h))
  exact ge_of_tendsto curve_strong ((eventually_gt_atTop (h+1)).mono fun x a =>
    (curve_strict p (p.trans a) a).le)

theorem calibrate {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃! h : ℝ, 0 < h ∧ curve h = r := by
  obtain ⟨b,hb,c⟩ := ((eventually_gt_atTop 0).and
    (curve_strong.eventually (lt_mem_nhds hr.2))).exists
  obtain ⟨a,ha,k⟩ := intermediate_value_Icc hb.le curve_cont.continuousOn
    (show r ∈ Icc _ _ from ⟨curve_zero.trans_le hr.1.le,c.le⟩)
  have p := ha.1.lt_of_ne (by rintro rfl; exact hr.1.ne (curve_zero.symm.trans k))
  exact ⟨a,⟨p,k⟩,fun y hy => curve_strict.injOn hy.1 p (hy.2.trans k.symm)⟩

theorem uniform_bound {h : ℝ} (hh : 0 ≤ h) (p : Pair) :
    |divided h p| ≤ weakConstant + 1 + 4*π := by
  have a := weakConstant_pos
  rcases le_or_gt h 1 with t|t
  · apply (divided_bound _ _).trans
    have k := mul_le_mul_of_nonneg_left (pow_le_one₀ hh t (n := 2)) a.le
    linarith [pi_pos]
  have k := (divided_err (zero_lt_one.trans t) p).trans (div_le_self (by positivity) t.le)
  have u := leading_le p
  linarith [abs_sub_abs_le_abs_sub (divided h p) (leading p)]

end
end Theory.PlaneWave.BES
