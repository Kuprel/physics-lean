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

end
end Theory.PlaneWave.BES
