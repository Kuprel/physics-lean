import math.BMNBetheSlope
import math.BMNBetheContact

/-!
# Differentiating the exact finite-charge quantization rule
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set

def speedFreq (x w : ℝ) := (w^2-1)*cos x/(w*sin x)
def aspect (J : ℕ) (g x : ℝ) := alpha x (freq J g x)
def lengthLog (J : ℕ) (g x : ℝ) := log (cos x) - log (cos (aspect J g x))

variable {x g : ℝ}

theorem freq_deriv (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt (freq J g) (speedFreq x (freq J g x)) x := by
  have u := ((((band_deriv J x).const_mul g).const_add 1).sqrt
    (by unfold band; positivity))
  change HasDerivAt (freq J g) (g*velocity J x/(2*freq J g x)) x at u
  have k : freq J g x^2-1 = g*band J x := by rw [freq_sq J hg]; ring
  have s := positive_sin hx
  have f := freq_pos J hg x
  convert! u using 1
  rw [speedFreq,k,velocity,band,waveNumber]
  field_simp

theorem aspect_deriv (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt (aspect J g) (speed x (freq J g x)) x := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have s := positive_sin hx
  have f := freq_pos J hg x
  have k := ((hasDerivAt_tan c.ne').fun_div (freq_deriv J hg hx) f.ne').arctan
  convert! k using 1
  rw [speed,speedFreq,tan_eq_sin_div_cos]
  field_simp
  linear_combination (freq J g x)^2*(sin_sq_add_cos_sq x)

theorem freq_div_sin_deriv (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt (fun y => freq J g y / sin y)
      (-cos x / (freq J g x*sin x^2)) x := by
  have s := positive_sin hx
  have f := freq_pos J hg x
  convert! (freq_deriv J hg hx).fun_div (hasDerivAt_sin x) s.ne' using 1
  rw [speedFreq]
  field_simp
  ring

theorem length_deriv (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt (lengthLog J g)
      (-tan x + tan x/freq J g x*speed x (freq J g x)) x := by
  have c := cos_pos_of_mem_Ioo (in_strip hx)
  have t := cos_alpha x (freq J g x)
  have k := (aspect_deriv J hg hx).cos.log t.ne'
  convert! ((hasDerivAt_cos x).log c.ne').sub k using 1
  rw [show tan x/freq J g x = tan (aspect J g x) by rw [aspect,alpha,tan_arctan],
    tan_eq_sin_div_cos,tan_eq_sin_div_cos]
  ring

end
end Theory.PlaneWave.Bethe
