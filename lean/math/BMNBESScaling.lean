import math.BMNBESSelection
import math.BMNBESStringLimit
import math.BMNBetheScaled

/-!
# The full scattering equation at bounded scaled momentum
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open Bethe (freq waveNumber band scaledFreq scaledWave)

variable {α : Type*} {l : Filter α} {J : α → ℕ} {X : α → ℝ} {g u : ℝ}

theorem large_h (hJ : Tendsto J l atTop) (hg : 0 < g) :
    Tendsto (fun i => coupling (J i) g) l atTop :=
  (tendsto_natCast_atTop_atTop.comp hJ).atTop_mul_const (by positivity)

theorem small_angle (hJ : Tendsto J l atTop)
    (t : Tendsto (fun i => J i*X i) l (𝓝 u)) : Tendsto X l (𝓝 0) := by
  apply (t.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hJ)).congr'
  filter_upwards [hJ.eventually (eventually_gt_atTop 0)] with i hi
  rw [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity)]

theorem large_wave (hJ : Tendsto J l atTop) (t : Tendsto (fun i => J i*X i) l (𝓝 u)) :
    Tendsto (fun i => waveNumber (J i) (X i)) l (𝓝 (u/π)) := by
  have a := (continuous_sinc.tendsto _).comp (small_angle hJ t)
  have b := (t.div_const π).mul a
  rw [sinc_zero,mul_one] at b
  apply b.congr
  intro i
  rw [waveNumber,← Bethe.sinc_identity,Function.comp_apply]
  ring

theorem large_freq (g : ℝ) (hJ : Tendsto J l atTop)
    (t : Tendsto (fun i => J i*X i) l (𝓝 u)) :
    Tendsto (fun i => freq (J i) g (X i)) l (𝓝 (scaledFreq g 0 u)) := by
  rw [scaledFreq,scaledWave,zero_mul,sinc_zero,mul_one]
  exact (((large_wave hJ t).pow 2).const_mul g |>.const_add 1).sqrt

theorem strong_response {H W : α → ℝ} {w : ℝ} (hh : Tendsto H l atTop)
    (hx : Tendsto X l (𝓝 0)) (hw : Tendsto W l (𝓝 w)) (hp : 1 ≤ w) :
    Tendsto (fun i => response (H i) (X i) (W i)) l (𝓝 (Bethe.response 1 0 w)) := by
  have a := (base_limit hx hw hp).add
    (strong_extra hh hx hw (zero_lt_one.trans_le hp) (by simp))
  simpa only [response,Bethe.response,zero_mul,add_zero,one_mul] using a

theorem large_response (hg : 0 < g) (hJ : Tendsto J l atTop)
    (t : Tendsto (fun i => J i*X i) l (𝓝 u)) :
    Tendsto (fun i => response (coupling (J i) g) (X i) (freq (J i) g (X i)))
      l (𝓝 (Bethe.response 1 0 (scaledFreq g 0 u))) := by
  have a : 1 ≤ scaledFreq g 0 u := by
    rw [scaledFreq,le_sqrt (by norm_num) (by positivity)]
    simpa using mul_nonneg hg.le (sq_nonneg (scaledWave 0 u))
  exact strong_response (large_h hJ hg) (small_angle hJ t) (large_freq g hJ t) a

theorem large_residual (n : ℕ) (hg : 0 < g) (hJ : Tendsto J l atTop)
    (t : Tendsto (fun i => J i*X i) l (𝓝 u)) :
    Tendsto (fun i => residual (J i) n g (X i)) l (𝓝 (u-phaseSize n)) := by
  have a := small_angle hJ t
  have b := (a.mul ((large_freq g hJ t).sub_const 1)).mul (large_response hg hJ t)
  have r := ((t.add a).sub_const (phaseSize n)).sub b
  simpa only [residual,add_mul,one_mul,add_zero,zero_mul,sub_zero] using r

end
end Theory.PlaneWave.BES
