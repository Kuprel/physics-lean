import physics.Constants
import math.ScaleBounds

/-!
# Numerical Planck scales

Compute with the exact reduced Planck constant at the specified central
value of G. The inequalities refer to that input, with no claim about
the unknown error in a measurement of G.
-/
namespace Theory.Scales
open Real

/-- Reduced Planck constant in J s, computed from C2. -/
noncomputable def hbar_SI : ℝ := QEDCoulomb.planckSI / (2 * π)

/-- One gigaelectronvolt in joules from the charge in C3. -/
noncomputable def GeV : ℝ := 10^9 * QEDCoulomb.chargeSI

theorem reduced_planck_normalization : hbar_SI * (2 * π) = QEDCoulomb.planckSI :=
  div_mul_cancel₀ _ (by positivity)

theorem GeV_value : GeV = 1.602176634e-10 := by
  norm_num [GeV, QEDCoulomb.chargeSI]

theorem reduced_planck_bounds :
    1.054571817e-34 < hbar_SI ∧ hbar_SI < 1.054571818e-34 := by
  have den : 0 < 2 * π := by positivity
  rw [hbar_SI,lt_div_iff₀ den,div_lt_iff₀ den]
  unfold QEDCoulomb.planckSI
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

/-- Propagate the same reduced-action bounds to all three scales at
the specified central value of the gravitational input. -/
theorem central_intervals :
    (G_SI * 1.054571817e-34 / c_SI^3 < G_SI * hbar_SI / c_SI^3 ∧
      G_SI * hbar_SI / c_SI^3 < G_SI * 1.054571818e-34 / c_SI^3) ∧
    (1.054571817e-34 * c_SI^5 / G_SI < hbar_SI * c_SI^5 / G_SI ∧
      hbar_SI * c_SI^5 / G_SI < 1.054571818e-34 * c_SI^5 / G_SI) ∧
    (1.054571817e-34 * c_SI / (2 * G_SI) < hbar_SI * c_SI / (2 * G_SI) ∧
      hbar_SI * c_SI / (2 * G_SI) < 1.054571818e-34 * c_SI / (2 * G_SI)) :=
  scale_intervals (by norm_num [G_SI]) ⟨le_rfl, le_rfl⟩ (by norm_num) reduced_planck_bounds
    (by norm_num [c_SI])

/-- **The Planck length is about `1.616e-35` metres.** Stated with squares so that no square
root is needed: `ℓ_P ^ 2 = G ħ / c ^ 3` lies between `(1.616e-35) ^ 2` and `(1.617e-35) ^ 2`. -/
theorem planck_length_value :
    (1.616e-35 : ℝ) ^ 2 < G_SI * hbar_SI / c_SI ^ 3 ∧
      G_SI * hbar_SI / c_SI ^ 3 < (1.617e-35 : ℝ) ^ 2 := by
  refine ⟨lt_of_le_of_lt ?_ central_intervals.1.1, lt_of_lt_of_le central_intervals.1.2 ?_⟩ <;>
    norm_num [G_SI, c_SI]

/-- **The Planck energy is about `1.22e19` GeV.** Stated with squares: `E_P ^ 2 = ħ c ^ 5 / G`
lies between `(1.220e19 GeV) ^ 2` and `(1.221e19 GeV) ^ 2`. -/
theorem planck_energy_value :
    (1.220e19 * GeV) ^ 2 < hbar_SI * c_SI ^ 5 / G_SI ∧
      hbar_SI * c_SI ^ 5 / G_SI < (1.221e19 * GeV) ^ 2 := by
  refine ⟨lt_of_le_of_lt ?_ central_intervals.2.1.1, lt_of_lt_of_le central_intervals.2.1.2 ?_⟩ <;>
    norm_num [G_SI, c_SI, GeV_value]

/-- The squared ratio at the reference energy in C8. -/
theorem lhc_suppression_value :
    (1.2e-30 : ℝ) < (colliderGeV * GeV) ^ 2 / (hbar_SI * c_SI ^ 5 / G_SI) ∧
      (colliderGeV * GeV) ^ 2 / (hbar_SI * c_SI ^ 5 / G_SI) < (1.3e-30 : ℝ) := by
  apply suppression_interval (sq_nonneg _) planck_energy_value <;>
    norm_num [colliderGeV, GeV_value]

/-- The gravitational factor for stress measured in energy per volume,
with the time coordinate expressed as a length. -/
noncomputable def newtonLength : ℝ := G_SI / c_SI ^ 4

/-- Reduced Planck constant times the conversion from time to length. -/
noncomputable def actionLength : ℝ := hbar_SI * c_SI

theorem newtonLength_pos : 0 < newtonLength := by
  unfold newtonLength G_SI c_SI
  positivity

theorem hbar_pos : 0 < hbar_SI :=
  lt_trans (by norm_num) reduced_planck_bounds.1

theorem actionLength_pos : 0 < actionLength := by
  unfold actionLength hbar_SI QEDCoulomb.planckSI c_SI
  positivity

theorem area_factor : newtonLength * actionLength = G_SI * hbar_SI / c_SI ^ 3 := by
  have nz : c_SI ≠ 0 := by norm_num [c_SI]
  unfold newtonLength actionLength
  field_simp

end Theory.Scales
