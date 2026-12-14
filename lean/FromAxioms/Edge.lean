import Mathlib
import FromAxioms.Scales

/-!
# The edge: where the two lengths meet

The section "Where the formula stops" of the page holds one quantum fact against one gravity
fact and reads off a smallest meaningful length. Its figure draws two lengths for every
mass and says where they cross. This file checks that arithmetic.

* `smallest_length`: a probe fine enough to see the distance `Δx` has its own horizon. The
  horizon stays inside `Δx` exactly when `Δx` is at least `√2` Planck lengths.
* `smallest_length_value`: that length is between `2.2e-35` and `2.3e-35` metres.
* `crossing_mass`, `crossing_length`: the quantum blur `ħ / (m c)` of a mass equals its
  horizon radius `2 G m / c²` at one mass only, and there both equal `√2` Planck lengths.
* `crossing_mass_value`: that mass is between 15 and 16 micrograms.
* `heavier_is_colder`: a heavier black hole has a lower temperature.
* `volume_count_over_area_bound`: counting one cell for each Planck volume gives more than
  the area bound allows, by a factor that grows with the radius.
* `universe_qubits`: the area bound for a horizon `1.7e26` metres away is about `5e122` bits.

The physics that goes in is taken as given: the energy `ħ c / Δx` needed to resolve `Δx`, the
horizon radius `2 G E / c⁴` of an energy `E`, and the temperature of a black hole.
-/

namespace FromAxioms.Edge

open Real
open FromAxioms.Scales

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

/-- **The smallest length is about `2.3e-35` metres.** Stated with squares so that no square
root is needed: `2 G ħ / c³` lies between `(2.2e-35)²` and `(2.3e-35)²`. -/
theorem smallest_length_value :
    (2.2e-35 : ℝ) ^ 2 < 2 * (G_SI * hbar_SI / c_SI ^ 3) ∧
      2 * (G_SI * hbar_SI / c_SI ^ 3) < (2.3e-35 : ℝ) ^ 2 := by
  unfold G_SI hbar_SI c_SI
  constructor <;> norm_num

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

/-- **The crossing mass is about 15 micrograms.** Stated with squares: `ħ c / (2 G)` lies
between `(1.5e-8 kg)²` and `(1.6e-8 kg)²`. -/
theorem crossing_mass_value :
    (1.5e-8 : ℝ) ^ 2 < hbar_SI * c_SI / (2 * G_SI) ∧
      hbar_SI * c_SI / (2 * G_SI) < (1.6e-8 : ℝ) ^ 2 := by
  unfold G_SI hbar_SI c_SI
  constructor <;> norm_num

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

/-! ## Everything one observer can see -/

/-- **About `5 × 10¹²²` qubits.** The expansion of the universe gives every observer a
horizon about `R = 1.7e26` metres away. Its area is `4 π R²`. The area bound allows
`A / (4 ℓ_P² ln 2) = π R² / (ℓ_P² ln 2)` bits. That number lies between `4.9e122` and
`5.1e122`. -/
theorem universe_qubits :
    (4.9e122 : ℝ) < π * (1.7e26 : ℝ) ^ 2 / (G_SI * hbar_SI / c_SI ^ 3 * Real.log 2) ∧
      π * (1.7e26 : ℝ) ^ 2 / (G_SI * hbar_SI / c_SI ^ 3 * Real.log 2) < (5.1e122 : ℝ) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hL : (0 : ℝ) < G_SI * hbar_SI / c_SI ^ 3 := by
    unfold G_SI hbar_SI c_SI
    norm_num
  have n1 : (4.9e122 : ℝ) * (G_SI * hbar_SI / c_SI ^ 3 * 0.6931471808)
      < 3.14 * (1.7e26 : ℝ) ^ 2 := by
    unfold G_SI hbar_SI c_SI
    norm_num
  have n2 : (3.15 : ℝ) * (1.7e26 : ℝ) ^ 2
      < 5.1e122 * (G_SI * hbar_SI / c_SI ^ 3 * 0.6931471803) := by
    unfold G_SI hbar_SI c_SI
    norm_num
  have hR : (0 : ℝ) < (1.7e26 : ℝ) ^ 2 := by norm_num
  -- from here on the two numbers are just a positive length squared and a positive area
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = G_SI * hbar_SI / c_SI ^ 3 := ⟨_, rfl⟩
  obtain ⟨R2, hRdef⟩ : ∃ R2 : ℝ, R2 = (1.7e26 : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hLdef] at hL n1 n2 ⊢
  rw [← hRdef] at n1 n2 hR ⊢
  have hden : 0 < L * Real.log 2 := mul_pos hL (by linarith)
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos hL (sub_pos.mpr hl2), mul_pos hR (sub_pos.mpr hpi1)]
  · rw [div_lt_iff₀ hden]
    nlinarith [mul_pos hL (sub_pos.mpr hl1), mul_pos hR (sub_pos.mpr hpi2)]

end FromAxioms.Edge
