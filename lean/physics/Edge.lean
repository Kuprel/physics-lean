import physics.Scales
import math.Edge

/-! # Numerical crossing and horizon examples with the specified inputs -/
namespace Theory.Edge
open Real Scales

/-- **The smallest length is about `2.3e-35` metres.** Stated with squares so that no square
root is needed: `2 G ħ / c³` lies between `(2.2e-35)²` and `(2.3e-35)²`. -/
theorem smallest_length_value :
    (2.2e-35 : ℝ) ^ 2 < 2 * (G_SI * hbar_SI / c_SI ^ 3) ∧
      2 * (G_SI * hbar_SI / c_SI ^ 3) < (2.3e-35 : ℝ) ^ 2 := by
  unfold G_SI c_SI
  norm_num
  constructor <;> linarith only [reduced_planck_bounds.1,reduced_planck_bounds.2]

/-- **The crossing mass is about 15 micrograms.** Stated with squares: `ħ c / (2 G)` lies
between `(1.5e-8 kg)²` and `(1.6e-8 kg)²`. -/
theorem crossing_mass_value :
    (1.5e-8 : ℝ) ^ 2 < hbar_SI * c_SI / (2 * G_SI) ∧
      hbar_SI * c_SI / (2 * G_SI) < (1.6e-8 : ℝ) ^ 2 := by
  unfold G_SI c_SI
  norm_num
  constructor <;> linarith only [reduced_planck_bounds.1,reduced_planck_bounds.2]

/-- **About `5 × 10¹²²` bits.** Take a sphere of radius `R = 1.7e26` metres.
If the count bound applies, its area `4 π R²` gives a maximum of
`A / (4 ℓ_P² ln 2) = π R² / (ℓ_P² ln 2)` bits. That number lies between `4.9e122` and
`5.1e122`. -/
theorem universe_qubits :
    (4.9e122 : ℝ) < π * radiusSI ^ 2 / (G_SI * hbar_SI / c_SI ^ 3 * Real.log 2) ∧
      π * radiusSI ^ 2 / (G_SI * hbar_SI / c_SI ^ 3 * Real.log 2) < (5.1e122 : ℝ) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hL : (0 : ℝ) < G_SI * hbar_SI / c_SI ^ 3 := by
    exact lt_of_le_of_lt (sq_nonneg _) planck_length_value.1
  have n1 : (4.9e122 : ℝ) * (G_SI * hbar_SI / c_SI ^ 3 * 0.6931471808)
      < 3.14 * radiusSI ^ 2 := by
    unfold radiusSI
    linarith only [planck_length_value.1,planck_length_value.2]
  have n2 : (3.15 : ℝ) * radiusSI ^ 2
      < 5.1e122 * (G_SI * hbar_SI / c_SI ^ 3 * 0.6931471803) := by
    unfold radiusSI
    linarith only [planck_length_value.1,planck_length_value.2]
  have hR : (0 : ℝ) < radiusSI ^ 2 := by norm_num [radiusSI]
  -- from here on the two numbers are just a positive length squared and a positive area
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = G_SI * hbar_SI / c_SI ^ 3 := ⟨_, rfl⟩
  obtain ⟨R2, hRdef⟩ : ∃ R2 : ℝ, R2 = radiusSI ^ 2 := ⟨_, rfl⟩
  rw [← hLdef] at hL n1 n2 ⊢
  rw [← hRdef] at n1 n2 hR ⊢
  have hden : 0 < L * Real.log 2 := mul_pos hL (by linarith)
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos hL (sub_pos.mpr hl2), mul_pos hR (sub_pos.mpr hpi1)]
  · rw [div_lt_iff₀ hden]
    nlinarith [mul_pos hL (sub_pos.mpr hl1), mul_pos hR (sub_pos.mpr hpi2)]

end Theory.Edge
