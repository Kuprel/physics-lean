import physics.Constants
import math.Charges

/-! # The residual-charge example at a specified hydrogen mass -/
namespace Theory.Charges
open Scales QEDCoulomb Real

/-- Coulomb coefficient in N m²/C², computed from the C5 central value. -/
noncomputable def coulombSI : ℝ := (4 * π * permittivitySI)⁻¹

theorem coulomb_normalization : 4 * π * permittivitySI * coulombSI = 1 := by
  exact mul_inv_cancel₀ (by unfold permittivitySI; positivity)

theorem coulomb_bounds : 8.98e9 < coulombSI ∧ coulombSI < 8.99e9 := by
  have h : 0 < 4 * π * permittivitySI := by unfold permittivitySI; positivity
  rw [coulombSI,← one_div,lt_div_iff₀ h,div_lt_iff₀ h]
  unfold permittivitySI
  constructor <;> linarith only [pi_lt_d6,pi_gt_d6]

/-- A residual fraction of one part in 10¹⁸ gives the larger electrical
force for these inputs. At eight parts in 10¹⁹ gravity wins. -/
theorem electric_beats_gravity :
    G_SI * hydrogenMassSI ^ 2 < coulombSI * (1e-18 * chargeSI) ^ 2 ∧
      coulombSI * (8e-19 * chargeSI) ^ 2 < G_SI * hydrogenMassSI ^ 2 := by
  unfold G_SI hydrogenMassSI chargeSI
  norm_num
  constructor <;> linarith only [coulomb_bounds.1,coulomb_bounds.2]

end Theory.Charges
