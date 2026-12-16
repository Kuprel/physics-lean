import FromAxioms.RindlerMixing
import FromAxioms.ModeCount
import FromAxioms.PhysicalInputs

/-!
# Accelerated thermometry from the mode count

Use the two canonical oscillators at fixed boost frequency, with the
creation coefficient positive for the phase convention of RindlerWaves.
Calibrate a thermometer by inverting the mean occupation of a Bose
oscillator of known frequency. Compare that reading with the least
imaginary period of the separate worldline correlator model.
-/
namespace FromAxioms.RindlerThermometer
noncomputable section
open RindlerMixing RindlerWaves RindlerProduct ModeCount Real

def frequency (c a ω : ℝ) := c * ω / a

variable {c a ω hbar kB : ℝ}

/-- The observer's proper time fixes the boost frequency and its sign. -/
theorem observer (hc : 0 < c) (ha : 0 < a) (ω t : ℝ) :
    plane (frequency c a ω) (a*t/c) 0 =
      ((-(a * (Horizon.obsT c a t - Horizon.obsX c a t / c)) / c : ℝ) : ℂ)
        ^ (Complex.I * (frequency c a ω : ℂ)) := by
  rw [frequency,← Unruh.rindler_mode_eq_cpow c a ω t hc.ne' ha.ne',plane]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne',Complex.ofReal_ne_zero.mpr ha.ne']
  ring

def number (c a ω : ℝ) :=
  (occupation false true (α (frequency c a ω)) (β (frequency c a ω))).re

theorem canonical (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    let s := frequency c a ω
    lower false true (α s) (β s) * raise false true (α s) (β s) -
      raise false true (α s) (β s) * lower false true (α s) (β s) = 1 :=
  ModeCount.canonical _ _ _ _ (RindlerMixing.norm (div_pos (mul_pos hc hw) ha))

theorem count (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    number c a ω = 1 / (Real.exp (2 * π * (c*ω) / a) - 1) := by
  have hs : 0 < frequency c a ω := div_pos (mul_pos hc hw) ha
  apply ModeCount.planck_count _ _ _ _ (c*ω) a ha (mul_pos hc hw) (RindlerMixing.norm hs)
  rw [β,mul_pow,ratio,← Real.exp_nat_mul,mul_comm]
  congr 2
  unfold frequency
  push_cast
  ring

def reading (hbar kB c a ω : ℝ) :=
  hbar * ω / (kB * Real.log (1 + (number c a ω)⁻¹))

theorem calibrated (hh : 0 < hbar) (hk : 0 < kB) (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    reading hbar kB c a ω = Unruh.kmsTemperature hbar kB (2 * π * c / a) := by
  rw [reading,count hc ha hw,one_div,inv_inv,add_sub_cancel,Real.log_exp,Unruh.kmsTemperature]
  field_simp

theorem thermal_reading (hh : 0 < hbar) (hk : 0 < kB) (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    PhysicalInputs.ThermalReading (Unruh.vacuumOnWorldline c a) (reading hbar kB c a ω) hbar kB := by
  intro P hp
  have hl : IsLeast {b : ℝ | 0 < b ∧ ∀ t : ℝ, t ≠ 0 →
      Unruh.vacuumOnWorldline c a (t + b * Complex.I) = Unruh.vacuumOnWorldline c a t}
      (2 * π * c / a) := by
    refine ⟨⟨by positivity,fun t _ => Unruh.vacuumOnWorldline_periodic c a hc.ne' ha.ne' t⟩,?_⟩
    rintro b ⟨hb,he⟩
    by_contra! h
    exact (Unruh.vacuumOnWorldline_no_smaller_period c a b hc ha hb h 1 one_ne_zero).2.2
      (he 1 one_ne_zero)
  rw [hp.unique hl,calibrated hh hk hc ha hw]

theorem temperature (hh : 0 < hbar) (hk : 0 < kB) (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    reading hbar kB c a ω = hbar * a / (2 * π * c * kB) :=
  PhysicalInputs.temperature_of_correlator _ _ _ _ _ _ hc ha hk.ne' rfl
    (thermal_reading hh hk hc ha hw)

end
end FromAxioms.RindlerThermometer
