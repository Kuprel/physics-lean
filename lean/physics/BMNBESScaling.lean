import math.BMNBESScaling
import physics.BMNBESSelection
import physics.BMNBESStringLimit

/-!
# The full scattering equation at bounded scaled momentum
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open Bethe (freq waveNumber band scaledFreq scaledWave)

variable {α : Type*} {l : Filter α} {J : α → ℕ} {X : α → ℝ} {g u : ℝ}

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
