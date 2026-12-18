import Mathlib
import math.Scales

/-!
# Where the two lengths meet

The section "Where the formula stops" of the page holds one quantum fact against one gravity
fact and reads off a smallest meaningful length. Its figure draws two lengths for every
mass and says where they cross. This file checks that arithmetic.

* `smallest_length`: a probe fine enough to see the distance `Δx` has its own horizon. The
  horizon stays inside `Δx` exactly when `Δx` is at least `√2` Planck lengths.
* `crossing_mass`, `crossing_length`: the quantum blur `ħ / (m c)` of a mass equals its
  horizon radius `2 G m / c²` at one mass only, and there both equal `√2` Planck lengths.
* `heavier_is_colder`: a heavier black hole has a lower temperature.
* `volume_count_over_area_bound`: counting one cell for each Planck volume gives more than
  the area bound allows, by a factor that grows with the radius.

The physics that goes in is taken as given: the energy `ħ c / Δx` needed to resolve `Δx`, the
horizon radius `2 G E / c⁴` of an energy `E`, and the temperature of a black hole.
-/

namespace Theory.Edge

open Real
open Theory.Scales

/-! ## A smallest meaningful length -/

/-- **A smallest meaningful length.** To see detail of size `Δx` a probe needs the energy
`ħ c / Δx`. That energy has the horizon radius `(2 G / c⁴) · (ħ c / Δx)`. The horizon does
not swallow the region exactly when `Δx` is at least `√(2 G ħ / c³)`, which is `√2` Planck
lengths. -/
theorem smallest_length (G hbar c dx : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hx : 0 < dx) :
    2 * G / c ^ 4 * (hbar * c / dx) ≤ dx ↔ Real.sqrt (2 * (G * hbar / c ^ 3)) ≤ dx := by
  have h1 : 2 * G / c ^ 4 * (hbar * c / dx) = 2 * (G * hbar / c ^ 3) / dx := by
    field_simp
  rw [h1, div_le_iff₀ hx, Real.sqrt_le_iff]
  constructor
  · intro h
    refine ⟨hx.le, ?_⟩
    rw [sq]
    exact h
  · intro h
    have h2 := h.2
    rw [sq] at h2
    exact h2

/-! ## Two lengths for every mass -/

/-- The quantum blur of a mass `m`: the finest scale at which it can be located. -/
noncomputable def blur (hbar c m : ℝ) : ℝ := hbar / (m * c)

/-- The horizon radius of a mass `m`: the size at which it would be a black hole. -/
noncomputable def horizon (G c m : ℝ) : ℝ := 2 * G * m / c ^ 2

/-- **Where the two lines cross.** The blur of a mass equals its horizon radius exactly when
`m² = ħ c / (2 G)`. That is the Planck mass divided by `√2`. -/
theorem crossing_mass (G hbar c m : ℝ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) :
    blur hbar c m = horizon G c m ↔ m ^ 2 = hbar * c / (2 * G) := by
  unfold blur horizon
  rw [div_eq_iff (mul_ne_zero hm.ne' hc.ne'), div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero 2 hc.ne'), eq_div_iff (mul_ne_zero two_ne_zero hG.ne')]
  constructor
  · intro h
    have h2 : m ^ 2 * (2 * G) * c = hbar * c * c := by linear_combination -h
    exact mul_right_cancel₀ hc.ne' h2
  · intro h
    linear_combination -c * h

/-- At the crossing point both lengths are `√2` Planck lengths: the square of the blur is
`2 G ħ / c³`. -/
theorem crossing_length (G hbar c m : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (h : m ^ 2 = hbar * c / (2 * G)) :
    blur hbar c m ^ 2 = 2 * (G * hbar / c ^ 3) := by
  unfold blur
  rw [div_pow, mul_pow, h]
  field_simp

/-- Light masses: when `m² < ħ c / (2 G)` the blur is wider than the horizon, so the mass
can never be squeezed inside its own horizon. -/
theorem blur_wider_for_light_masses (G hbar c m : ℝ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m)
    (h : m ^ 2 < hbar * c / (2 * G)) : horizon G c m < blur hbar c m := by
  unfold blur horizon
  have h2G : (0 : ℝ) < 2 * G := by positivity
  rw [lt_div_iff₀ h2G] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h hc]

/-! ## Black holes -/

/-- **Heavier black holes are colder.** -/
theorem heavier_is_colder (G hbar c kB M₁ M₂ : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hk : 0 < kB) (h1 : 0 < M₁) (h12 : M₁ < M₂) :
    temperature G hbar c kB M₂ < temperature G hbar c kB M₁ := by
  unfold temperature
  have hpi := Real.pi_pos
  have hden : 8 * π * G * M₁ * kB < 8 * π * G * M₂ * kB := by
    have : 0 < 8 * π * G * kB := by positivity
    nlinarith
  exact div_lt_div_of_pos_left (by positivity) (by positivity) hden

/-- **Volume overshoots area.** Count one cell for each Planck volume inside a sphere of
radius `R`, and compare with the area bound `A / (4 ℓ²)`. The first count is larger by the
factor `(4 / 3) · (R / ℓ)`, which grows without limit as the sphere grows. -/
theorem volume_count_over_area_bound (R l : ℝ) (hR : 0 < R) (hl : 0 < l) :
    (4 / 3 * π * R ^ 3 / l ^ 3) / (4 * π * R ^ 2 / (4 * l ^ 2)) = 4 / 3 * (R / l) := by
  have hpi := Real.pi_pos
  field_simp

end Theory.Edge
