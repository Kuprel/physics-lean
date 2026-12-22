import math.BMNBESSeries
import physics.BMNBESWeak

/-!
# Convergence and continuous extension in the coupling and both kinematic parameters
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

variable {b h x w : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem divided_bound (h : ℝ) (p : Pair) :
    |divided h p| ≤ weakConstant*h^2 := by
  by_cases z : h = 0
  · simp [z,divided]
  rw [divided,abs_div,div_le_iff₀ (abs_pos.mpr z)]
  apply (weak_bound (lower_pos p) _ h).trans_eq
  rw [pow_succ, sq_abs, mul_assoc]

theorem divided_cont (p : Pair) : Continuous (fun h => divided h p) := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  by_cases z : h = 0
  · subst h
    rw [ContinuousAt,show divided 0 p = 0 by simp [divided],
      tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have t : Tendsto (fun h : ℝ => weakConstant*h^2) (𝓝 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun v : ℝ => v) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).const_mul weakConstant
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => norm_nonneg _) (fun _ => by rw [Real.norm_eq_abs]; exact divided_bound _ _)
  exact (coeff_cont _ _).continuousAt.div continuousAt_id z

theorem series_sum (h x : ℝ) (hw : 0 < w) :
    HasSum (waveTerm h x w) (series h x w) :=
  (pair_sum x hw (divided_bound h)).hasSum

theorem series_limit (hh : Tendsto H l (𝓝 h)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) :
    Tendsto (fun i => series (H i) (X i) (W i)) l (𝓝 (series h x w)) := by
  refine dominated (X := X) (d := fun i => divided (H i)) (f := waveTerm h x w)
    (c := weakConstant*(h^2+1)) hw hp ?_ ?_
  · filter_upwards [(hh.pow 2).eventually (ge_mem_nhds (lt_add_one _))] with i hi p
    exact (divided_bound _ p).trans (mul_le_mul_of_nonneg_left hi weakConstant_pos.le)
  intro p
  exact (profile_limit hx hw hp p).mul (((divided_cont p).tendsto _).comp hh)

theorem extra_limit (hh : Tendsto H l (𝓝 h)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) (hs : sinc x ≠ 0) :
    Tendsto (fun i => extra (H i) (X i) (W i)) l (𝓝 (extra h x w)) :=
  (((ratio_limit hw hp).const_mul _).div ((continuous_sinc.tendsto _).comp hx) hs).mul
    (series_limit hh hx hw hp)

end
end Theory.PlaneWave.BES
