import math.BMNBESStringLimit
import physics.BMNBESSeries

/-!
# A uniform error estimate for the summed phase in the string limit
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

variable {b h x w : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem string_error (hh : 0 < h) (x : ℝ) (hw : 0 < w)
    (hb : |Bethe.ratio w| ≤ b) (ht : b < 1) :
    |series h x w - Bethe.series x w| ≤ mass b * (4*π/h) := by
  have z := pair_total (x := x) hb ht (d := fun p => divided h p - leading p)
    (divided_err hh)
  simp only [mul_sub] at z
  rw [(pair_sum x hw (divided_bound h)).tsum_sub (pair_sum x hw leading_le),
    leading_sum x hw] at z
  exact z

theorem strong_series (hh : Tendsto H l atTop) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) :
    Tendsto (fun i => series (H i) (X i) (W i)) l (𝓝 (Bethe.series x w)) := by
  obtain ⟨b,hb,ht⟩ := exists_between (Bethe.ratio_bound hp)
  have s : Tendsto (fun i => series (H i) (X i) (W i) - Bethe.series (X i) (W i)) l
      (𝓝 0) := by
    have v : Tendsto (fun i => mass b * (4*π/H i)) l (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 4*π) |>.div_atTop hh).const_mul (mass b)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hh.eventually (eventually_gt_atTop 0),hw.eventually (lt_mem_nhds hp),
      (ratio_limit hw hp).abs.eventually (ge_mem_nhds hb)] with i hi u a
    rw [Real.norm_eq_abs]
    exact string_error hi _ u a ht
  simpa only [sub_add_cancel,zero_add] using s.add (Bethe.series_limit hx hw hp)

theorem strong_extra (hh : Tendsto H l atTop) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) (hs : sinc x ≠ 0) :
    Tendsto (fun i => extra (H i) (X i) (W i)) l (𝓝 (Bethe.extra x w)) :=
  (((ratio_limit hw hp).const_mul _).div ((continuous_sinc.tendsto _).comp hx) hs).mul
    (strong_series hh hx hw hp)

end
end Theory.PlaneWave.BES
