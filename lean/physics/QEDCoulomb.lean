import physics.Scales
import math.PlanckRatios

/-!
# Evaluating the electromagnetic coupling with SI inputs

The adjusted permittivity depends on the measured coupling. These checks
of the units and normalization cannot serve as independent predictions.
-/
namespace Theory.QEDCoulomb
open Scales

theorem inverse_alpha_SI (ε : ℝ) :
    (alpha chargeSI hbar_SI c_SI ε)⁻¹ = 2 * ε * planckSI * c_SI / chargeSI ^ 2 :=
  inverse_alpha chargeSI planckSI c_SI ε

/-- Propagate the stated input interval. A standard uncertainty on its
own provides no proof that the true value lies within this interval. -/
theorem inverse_alpha_bounds (ε : ℝ)
    (lo : permittivitySI - permittivityUncertainty ≤ ε)
    (hi : ε ≤ permittivitySI + permittivityUncertainty) :
    137.03599915 < (alpha chargeSI hbar_SI c_SI ε)⁻¹ ∧
      (alpha chargeSI hbar_SI c_SI ε)⁻¹ < 137.03599920 := by
  apply PlanckRatios.inverse_alpha_interval (h := planckSI) (c := c_SI) _ _ ⟨lo, hi⟩ <;>
    norm_num [planckSI, c_SI, chargeSI, permittivitySI, permittivityUncertainty]

theorem inverse_alpha_value :
    137.03599915 < (alpha chargeSI hbar_SI c_SI permittivitySI)⁻¹ ∧
      (alpha chargeSI hbar_SI c_SI permittivitySI)⁻¹ < 137.03599920 :=
  inverse_alpha_bounds _ (by unfold permittivityUncertainty; linarith)
    (by unfold permittivityUncertainty; linarith)

end Theory.QEDCoulomb
