import math.BMNCutoffForm

/-!
# The two weights grow at different rates
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Modes Filter Topology Real
variable {g : ℝ}

theorem size_eventually :
    ∀ᶠ m : ℕ in atTop, size m = √2 := by
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp [size,Modes.multiplicity,hm.ne']

theorem light_limit (hg : 0 < g) :
    Tendsto (light g) atTop (𝓝 0) := by
  have a : Tendsto (fun m => (1:ℝ)/(frequency g m * √2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((frequency_grows hg).atTop_mul_const (by positivity))
  apply a.congr'
  filter_upwards [size_eventually] with m hm
  exact (by simp [light,hm])

theorem heavy_slope (hg : 0 < g) :
    Tendsto (fun m : ℕ => heavy g m / m) atTop (𝓝 (√2 * √g)) := by
  have b := (tendsto_inv_atTop_zero.comp (frequency_grows hg)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (((frequency_slope hg.le).const_mul 2).sub b).div_const (√2)
  rw [sub_zero,show 2*√g/√2 = √2*√g by
    rw [div_eq_iff (by positivity),mul_right_comm,← sq,sq_sqrt (by norm_num)]] at h
  apply h.congr'
  filter_upwards [size_eventually] with m hm
  simp only [Function.comp_def,heavy,hm]
  ring

theorem denominator_rate (hg : 0 < g) (n : ℕ) :
    Tendsto (fun m : ℕ => (bulkEnergy g m - bulkEnergy g n)/m)
      atTop (𝓝 (2*√g)) := by
  have a : Tendsto (fun m : ℕ => bulkEnergy g n / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((frequency_slope hg.le).const_mul 2).sub a
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun _ => by simp only [bulkEnergy]; ring

end
end Theory.PlaneWave.Cutoff
