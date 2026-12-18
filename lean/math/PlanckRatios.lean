import math.Edge
import math.Charges
import math.QEDCoulomb

/-!
# A common dimensionless scale for gravity and electromagnetism

All parameters here are arbitrary real numbers. The claims compare
formulas, independently of how the inputs are measured or whether a
given system obeys those formulas.
-/
namespace Theory.PlanckRatios
open Real Edge Scales QEDCoulomb
noncomputable section

/-- The squared ratio of energy to the Planck energy. -/
def strength (G h c E : ℝ) := E^2 / (h * c^5 / G)

/-- The area of a sphere in units of four Planck areas times log 2. -/
def bits (G h c R : ℝ) := π * R^2 / (G * h / c^3 * log 2)

variable {G h c m R k ε e : ℝ}

/-- Mass, length and energy units cancel, including the choice of
time unit. -/
theorem unit_change (G h c E L M T : ℝ) (hL : L ≠ 0) (hM : M ≠ 0) (hT : T ≠ 0) :
    strength (L^3 / (M * T^2) * G) (L^2 * M / T * h) (L / T * c)
      (L^2 * M / T^2 * E) = strength G h c E := by
  unfold strength
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow, inv_pow]
  field_simp

theorem rest (G h c m : ℝ) : strength G h c (m * c^2) = G * m^2 / (h * c) := by
  by_cases hc : c = 0
  · simp [hc, strength]
  unfold strength
  rw [div_div_eq_mul_div, mul_pow]
  field_simp

/-- The relative ordering of the two lengths is a dimensionless test. -/
theorem length_ratio (G h c m : ℝ) :
    horizon G c m / blur h c m = 2 * strength G h c (m * c^2) := by
  rw [rest, horizon, blur]
  by_cases hc : c = 0
  · simp [hc]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- The factor 1/2 is fixed by the horizon radius and the reduced
wavelength conventions. -/
theorem crossing_iff (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) :
    blur h c m = horizon G c m ↔ strength G h c (m * c^2) = 1 / 2 := by
  have hb : 0 < blur h c m := by unfold blur; positivity
  rw [eq_comm, ← div_eq_one_iff_eq hb.ne', length_ratio]
  constructor <;> intro he <;> linarith

theorem entropy_strength (G h c k m : ℝ) :
    entropy G h c k m = 4 * π * k * strength G h c (m * c^2) := by
  rw [rest, entropy]
  ring

/-- In the area formula, the horizon bit budget is set by exactly the
same coupling as the energy expansion. -/
theorem horizon_bits (G h c m : ℝ) :
    bits G h c (horizon G c m) = 4 * π * strength G h c (m * c^2) / log 2 := by
  rw [rest, bits, horizon]
  by_cases hc : c = 0
  · simp [hc]
  by_cases hg : G = 0
  · simp [hg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp
  ring

/-- For a sphere of fixed radius the product loses its dependence
on the gravitational parameter. -/
theorem area_energy (hG : G ≠ 0) (h c R E : ℝ) :
    bits G h c R * strength G h c E = π * (E * R / (h * c))^2 / log 2 := by
  by_cases hc : c = 0
  · simp [hc, bits, strength]
  unfold bits strength
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem boundary_bits (hh : 0 < h) (hc : 0 < c) (hm : 0 < m)
    (eq : blur h c m = horizon G c m) :
    bits G h c (horizon G c m) = 2 * π / log 2 := by
  rw [horizon_bits, (crossing_iff hh hc hm).mp eq]
  ring

/-- The critical squared residual charge is the ratio of the
gravitational to the electromagnetic coupling. -/
theorem charge_ratio (hh : h ≠ 0) (hc : c ≠ 0) (G m ε e : ℝ) :
    G * m^2 / ((4 * π * ε)⁻¹ * e^2) =
      strength G h c (m * c^2) * (alpha e h c ε)⁻¹ := by
  rw [rest, alpha]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem force_iff (hh : h ≠ 0) (hc : c ≠ 0) (hε : 0 < ε) (he : e ≠ 0) (G m δ : ℝ) :
    G * m^2 < (4 * π * ε)⁻¹ * (δ * e)^2 ↔
      strength G h c (m * c^2) * (alpha e h c ε)⁻¹ < δ^2 := by
  rw [Charges.force_threshold G _ m e δ (by positivity) he, charge_ratio hh hc]

/-- A single interval for the electrostatic coefficient controls both
force comparisons. Each endpoint uses the adverse coefficient. -/
theorem force_interval {k k₀ k₁ G m e x y : ℝ} (bound : k₀ < k ∧ k < k₁)
    (large : G * m^2 < k₀ * (x * e)^2) (small : k₁ * (y * e)^2 < G * m^2) :
    G * m^2 < k * (x * e)^2 ∧ k * (y * e)^2 < G * m^2 :=
  ⟨large.trans_le (mul_le_mul_of_nonneg_right bound.1.le (sq_nonneg _)),
    (mul_le_mul_of_nonneg_right bound.2.le (sq_nonneg _)).trans_lt small⟩

/-- At fixed charge, Planck constant and speed, inverse coupling is
linear in permittivity. The enclosure remains conditional on the input
interval, without assigning it a probability. -/
theorem inverse_alpha_interval {p q l u : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c)
    (bounds : p ≤ ε ∧ ε ≤ q) (low : l < 2 * p * h * c / e^2)
    (high : 2 * q * h * c / e^2 < u) :
    l < (alpha e (h / (2 * π)) c ε)⁻¹ ∧ (alpha e (h / (2 * π)) c ε)⁻¹ < u := by
  rw [inverse_alpha]
  have mono : Monotone (fun t : ℝ => 2 * t * h * c / e^2) := by
    intro x y le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) hh) hc)
      (sq_nonneg _)
  exact ⟨low.trans_le (mono bounds.1), (mono bounds.2).trans_lt high⟩

end
end Theory.PlanckRatios
