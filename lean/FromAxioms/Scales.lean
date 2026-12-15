import Mathlib

/-!
# Scales: the Planck length, the Planck energy and black-hole entropy

These are the formulas behind page Step 11 ("One formula"), "The edge" and the
local thermodynamic argument for gravity.

* `planck_length_exponents`, `planck_time_exponents`, `planck_mass_exponents`: Newton's
  constant `G`, Planck's constant `ħ` and the top speed `c` combine into exactly one length,
  one time and one mass.
* `suppression_identity`: `(ℓ_P / r) ^ 2 = (E / E_P) ^ 2`, the size of what the one formula
  leaves out.
* `first_law`, `quarter_is_forced`: the area law for black-hole entropy and Hawking's
  temperature fit together as thermodynamics, and only with the factor one quarter. Both are
  about the four-dimensional Schwarzschild hole.
* `quarter_is_forced_three`: the same for the nonrotating three-dimensional BTZ hole. Given its
  mass and temperature, and an entropy proportional to its circumference, the first law holds
  only when the entropy is the circumference divided by `4 G`.
* `planck_length_value`, `planck_energy_value`, `lhc_suppression_value`: the numbers quoted
  on the page, checked from the measured constants.
* `jacobson_constant`: the algebra behind `G = c ^ 3 / (4 ħ η)`.

In this file `hbar` stands for `ħ`.
-/

namespace FromAxioms.Scales

open Real

/-! ### Only one length, one time, one mass -/

/-- **The Planck length is the only length.** `G` has units `L³ M⁻¹ T⁻²`, `ħ` has units
`L² M T⁻¹` and `c` has units `L T⁻¹`. So `G ^ a * ħ ^ b * c ^ d` has units
`L ^ (3a + 2b + d) * M ^ (-a + b) * T ^ (-2a - b - d)`. It is a length exactly when
`a = 1/2`, `b = 1/2`, `d = -3/2`. That combination is `√(G ħ / c ^ 3)`. -/
theorem planck_length_exponents (a b d : ℚ) :
    (3 * a + 2 * b + d = 1 ∧ -a + b = 0 ∧ -2 * a - b - d = 0) ↔
      (a = 1 / 2 ∧ b = 1 / 2 ∧ d = -3 / 2) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **The Planck time is the only time.** With the same units as in
`planck_length_exponents`, the product `G ^ a * ħ ^ b * c ^ d` is a time exactly when
`a = 1/2`, `b = 1/2`, `d = -5/2`. That combination is `√(G ħ / c ^ 5)`. -/
theorem planck_time_exponents (a b d : ℚ) :
    (3 * a + 2 * b + d = 0 ∧ -a + b = 0 ∧ -2 * a - b - d = 1) ↔
      (a = 1 / 2 ∧ b = 1 / 2 ∧ d = -5 / 2) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **The Planck mass is the only mass.** With the same units as in
`planck_length_exponents`, the product `G ^ a * ħ ^ b * c ^ d` is a mass exactly when
`a = -1/2`, `b = 1/2`, `d = 1/2`. That combination is `√(ħ c / G)`. -/
theorem planck_mass_exponents (a b d : ℚ) :
    (3 * a + 2 * b + d = 0 ∧ -a + b = 1 ∧ -2 * a - b - d = 0) ↔
      (a = -1 / 2 ∧ b = 1 / 2 ∧ d = 1 / 2) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-! ### How small the left-out terms are -/

/-- **Step 11, the size of what is left out.** Write `ℓ_P ^ 2 = G ħ / c ^ 3` for the Planck
length squared and `E_P ^ 2 = ħ c ^ 5 / G` for the Planck energy squared. An experiment at
energy `E` probes the distance `r = ħ c / E`. Then `(ℓ_P / r) ^ 2 = (E / E_P) ^ 2`. -/
theorem suppression_identity (G hbar c E : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hE : 0 < E) :
    (G * hbar / c ^ 3) / (hbar * c / E) ^ 2 = E ^ 2 / (hbar * c ^ 5 / G) := by
  field_simp

/-! ### Black holes as thermodynamics -/

/-- The entropy of a black hole of mass `M`: `kB * 4 π G M ^ 2 / (ħ c)`. -/
noncomputable def entropy (G hbar c kB M : ℝ) : ℝ := kB * (4 * π * G * M ^ 2) / (hbar * c)

/-- Hawking's temperature of a black hole of mass `M`: `ħ c ^ 3 / (8 π G M kB)`. -/
noncomputable def temperature (G hbar c kB M : ℝ) : ℝ := hbar * c ^ 3 / (8 * π * G * M * kB)

/-- The area of the horizon of a black hole of mass `M`: `16 π G ^ 2 M ^ 2 / c ^ 4`. -/
noncomputable def area (G c M : ℝ) : ℝ := 16 * π * G ^ 2 * M ^ 2 / c ^ 4

/-- The horizon is a sphere of radius `2 G M / c ^ 2`. -/
theorem area_eq_sphere (G c M : ℝ) : area G c M = 4 * π * (2 * G * M / c ^ 2) ^ 2 := by
  unfold area
  ring

/-- **The area law.** The entropy of a black hole is its horizon area divided by four Planck
areas, times Boltzmann's constant: `S = kB * Area / (4 ℓ_P ^ 2)` with `ℓ_P ^ 2 = G ħ / c ^ 3`. -/
theorem entropy_eq_area_law (G hbar c kB M : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c) :
    entropy G hbar c kB M = kB * area G c M / (4 * (G * hbar / c ^ 3)) := by
  unfold entropy area
  field_simp
  ring

/-- **The first law for black holes.** Add a little mass to a black hole. Its energy `M c ^ 2`
changes by Hawking's temperature times the change in entropy: `d(M c ^ 2) = T dS`. In symbols,
the derivative of the entropy with respect to `M` is `c ^ 2 / T`. -/
theorem first_law (G hbar c kB : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c) (hk : 0 < kB) :
    ∀ M > 0, HasDerivAt (entropy G hbar c kB) (c ^ 2 / temperature G hbar c kB M) M := by
  intro M hM
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h := (hasDerivAt_pow 2 M).const_mul (kB * (4 * π * G) / (hbar * c))
  have hfun : entropy G hbar c kB = fun x => kB * (4 * π * G) / (hbar * c) * x ^ 2 := by
    funext x
    unfold entropy
    ring
  rw [hfun]
  refine h.congr_deriv ?_
  unfold temperature
  norm_num
  field_simp
  norm_num

/-- **The quarter is forced.** Suppose the entropy of a black hole is `η * kB * Area / ℓ_P ^ 2`
for some number `η`. This fits Hawking's temperature through the first law only when
`η = 1/4`. -/
theorem quarter_is_forced (G hbar c kB : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hk : 0 < kB) (η : ℝ) :
    (∀ M > 0, HasDerivAt (fun M => η * (4 * entropy G hbar c kB M))
        (c ^ 2 / temperature G hbar c kB M) M) ↔ η = 1 / 4 := by
  constructor
  · intro H
    have h1 := H 1 one_pos
    have h2 := ((first_law G hbar c kB hG hh hc hk 1 one_pos).const_mul 4).const_mul η
    have h3 := h1.unique h2
    have hT : 0 < c ^ 2 / temperature G hbar c kB 1 := by
      unfold temperature
      positivity
    have h4 : c ^ 2 / temperature G hbar c kB 1 * (1 - 4 * η) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 hT.ne'
    · linarith
  · rintro rfl
    intro M hM
    have hfun : (fun M => (1 / 4 : ℝ) * (4 * entropy G hbar c kB M)) = entropy G hbar c kB := by
      funext x
      ring
    rw [hfun]
    exact first_law G hbar c kB hG hh hc hk M hM

/-- **The quarter is forced in three dimensions too.** This is the three-dimensional
companion of `quarter_is_forced`, for the nonrotating BTZ black hole of anti-de Sitter space
with radius `L`, in units with `ħ = c = k_B = 1`. Label the hole by its horizon radius `p`.
Its mass is `p ^ 2 / (8 G L ^ 2)` and its temperature is `κ / (2 π)` with surface gravity
`κ = p ^ 2 / (L ^ 2 p)`: these are `BTZ.mass L G p 0` and `BTZ.temperature L p 0`, written
out because this file does not import `BTZ`. Suppose the entropy is `η` times the
circumference `2 π p` divided by `G`, which in three dimensions is a length. The first law
`dM = T dS` holds for every size of hole only when `η = 1/4`, which is `BTZ.entropy`. The
formulas for the mass and the temperature are inputs here. -/
theorem quarter_is_forced_three (L G η : ℝ) (hL : L ≠ 0) (hG : G ≠ 0) :
    (∀ p > 0, deriv (fun x => x ^ 2 / (8 * G * L ^ 2)) p =
        p ^ 2 / (L ^ 2 * p) / (2 * π) * deriv (fun x => η * (2 * π * x / G)) p) ↔
      η = 1 / 4 := by
  have hM : ∀ p : ℝ, deriv (fun x => x ^ 2 / (8 * G * L ^ 2)) p = 2 * p / (8 * G * L ^ 2) := by
    intro p
    have h := (hasDerivAt_pow 2 p).div_const (8 * G * L ^ 2)
    rw [h.deriv]
    norm_num
  have hS : ∀ p : ℝ, deriv (fun x => η * (2 * π * x / G)) p = η * (2 * π / G) := by
    intro p
    have h := (((hasDerivAt_id' p).const_mul (2 * π)).div_const G).const_mul η
    rw [h.deriv]
    ring
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  constructor
  · intro H
    have h1 := H 1 one_pos
    rw [hM, hS] at h1
    field_simp at h1
    linarith
  · rintro rfl p hp
    rw [hM, hS]
    field_simp
    ring

/-! ### The numbers on the page -/

/-- Newton's constant in SI units, `m³ kg⁻¹ s⁻²` (CODATA 2018). -/
noncomputable def G_SI : ℝ := 6.67430e-11

/-- The reduced Planck constant in SI units, `J s`, to ten digits. -/
noncomputable def hbar_SI : ℝ := 1.054571817e-34

/-- The speed of light in SI units, `m / s` (exact). -/
noncomputable def c_SI : ℝ := 299792458

/-- One GeV in joules (exact). -/
noncomputable def GeV : ℝ := 1.602176634e-10

/-- **The Planck length is about `1.616e-35` metres.** Stated with squares so that no square
root is needed: `ℓ_P ^ 2 = G ħ / c ^ 3` lies between `(1.616e-35) ^ 2` and `(1.617e-35) ^ 2`. -/
theorem planck_length_value :
    (1.616e-35 : ℝ) ^ 2 < G_SI * hbar_SI / c_SI ^ 3 ∧
      G_SI * hbar_SI / c_SI ^ 3 < (1.617e-35 : ℝ) ^ 2 := by
  unfold G_SI hbar_SI c_SI
  constructor <;> norm_num

/-- **The Planck energy is about `1.22e19` GeV.** Stated with squares: `E_P ^ 2 = ħ c ^ 5 / G`
lies between `(1.220e19 GeV) ^ 2` and `(1.221e19 GeV) ^ 2`. -/
theorem planck_energy_value :
    (1.220e19 * GeV) ^ 2 < hbar_SI * c_SI ^ 5 / G_SI ∧
      hbar_SI * c_SI ^ 5 / G_SI < (1.221e19 * GeV) ^ 2 := by
  unfold G_SI hbar_SI c_SI GeV
  constructor <;> norm_num

/-- **At the LHC the left-out terms are about `1.2e-30` of the kept ones.** The collision
energy is 13600 GeV. The ratio `(E / E_P) ^ 2` lies between `1.2e-30` and `1.3e-30`. -/
theorem lhc_suppression_value :
    (1.2e-30 : ℝ) < (13600 * GeV) ^ 2 / (hbar_SI * c_SI ^ 5 / G_SI) ∧
      (13600 * GeV) ^ 2 / (hbar_SI * c_SI ^ 5 / G_SI) < (1.3e-30 : ℝ) := by
  unfold G_SI hbar_SI c_SI GeV
  constructor <;> norm_num

/-! ### Entropy density on a local horizon -/

/-- **The algebra behind `G = c ^ 3 / (4 ħ η)`.** Suppose every patch of horizon carries
entropy `η` per unit area, and `η` is one quarter per Planck area, `η = 1 / (4 ℓ_P ^ 2)` with
`ℓ_P ^ 2 = G ħ / c ^ 3`. Then the constant `c ^ 3 / (4 ħ η)` that appears in Jacobson's
derivation of Einstein's equation is Newton's constant `G`. -/
theorem jacobson_constant (G hbar c η : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hη : η = 1 / (4 * (G * hbar / c ^ 3))) : c ^ 3 / (4 * hbar * η) = G := by
  subst hη
  field_simp

end FromAxioms.Scales
