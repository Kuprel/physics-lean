import math.SwitchedDetector
import math.DetectorSpectrum
import math.HorizonReadings

/-! # Long-time detailed balance with smooth switching -/
namespace Theory.SwitchedDetector
open DetectorSpectrum Filter Topology Real HorizonReadings
noncomputable section

variable {c a E ℏ ω : ℝ} {χ : Test}

theorem spectral_rates (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    thermal (2*π*c/a) ω = ω * up 1 c a ω ∧
    thermal (2*π*c/a) (-ω) = ω * down 1 c a ω := by
  have h : thermal (2*π*c/a) ω = ω * up 1 c a ω := by
    rw [up,RindlerThermometer.count hc ha hw,thermal,ite_eq_right hw.ne',one_pow,one_mul,
      mul_one_div,show 2*π*c/a*ω = 2*π*(c*ω)/a by ring]
  refine ⟨h,?_⟩
  rw [reverse (by positivity) hw,h,spontaneous hc ha hw,up]
  ring

theorem accelerated (hc : 0 < c) (ha : 0 < a) (he : 0 < E) (hh : 0 < ℏ) (hχ : χ ≠ 0) :
    let F := thermal (VacuumModes.period (a/c))
    Tendsto (fun T => response χ F (E/ℏ) T / response χ F (-(E/ℏ)) T)
      atTop (𝓝 (exp (-2*π*c*E/(ℏ*a)))) := by
  intro F
  have hw := div_pos he hh
  have hb : 0 < 2*π*c/a := by positivity
  have r (x : ℝ) (hx : x ≠ 0) :
      Tendsto (response χ F x) atTop (𝓝 (mass χ * thermal (2*π*c/a) x)) := by
    have h : F = thermal (2*π*c/a) := by
      unfold F VacuumModes.period
      rw [div_div_eq_mul_div]
    rw [h]
    exact long_time χ _ _ _ (measurable _) (thermal_continuousAt hb hx) (growth hb)
  have u := r (E/ℏ) hw.ne'
  have d := r (-(E/ℏ)) (neg_ne_zero.mpr hw.ne')
  rw [(spectral_rates hc ha hw).1] at u
  rw [(spectral_rates hc ha hw).2] at d
  obtain ⟨_,hd,h⟩ := rates hc ha hw (one_ne_zero : (1:ℝ) ≠ 0)
  have hm := positive hχ
  have hu := u.div d (mul_ne_zero hm.ne' (mul_ne_zero hw.ne' hd.ne'))
  rw [mul_div_mul_left _ _ hm.ne',mul_div_mul_left _ _ hw.ne',
    h _ (least_period hc ha),show -(2*π*c/a*(E/ℏ)) = -2*π*c*E/(ℏ*a) by ring] at hu
  exact hu

theorem inertial_limit (χ : Test) (he : 0 < E) (hh : 0 < ℏ) :
    Tendsto (response χ inertial (E/ℏ)) atTop (𝓝 0) := by
  have hc : Continuous inertial := by unfold inertial; fun_prop
  have h (w : ℝ) : ‖inertial w‖ ≤ 0 + ‖w‖ := by
    rw [inertial,Real.norm_of_nonneg (le_max_right _ _),zero_add,Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hl := long_time χ _ (E/ℏ) _ hc.measurable hc.continuousAt h
  simpa only [inertial,max_eq_right (neg_nonpos.mpr (div_pos he hh).le),mul_zero] using hl

end
end Theory.SwitchedDetector
