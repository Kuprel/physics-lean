import math.ThermalLimit
import math.UnsolvedTargets

/-!
# Thermal energy from finite partition traces
-/

namespace UnsolvedTargets.BFSS
noncomputable section
open Theory LaplacePressure PressureSlope Set Filter Topology Real

/-- Finite partition traces at all positive inverse temperatures suffice
for existence of the energy in the registered definition. -/
theorem energy_of_trace {p : ℝ → ℝ} {f : ℕ → ℝ}
    (h : Data (fun _ => 1) f p) {T : ℝ} (hT : 0 < T) :
    thermalEnergy f T (mean (fun _ => 1) f T⁻¹) := by
  have ht := inv_pos.mpr hT
  refine ⟨exp (p T⁻¹),mean (fun _ => 1) f T⁻¹ * exp (p T⁻¹),?_,exp_pos _,?_,?_⟩
  · convert h.sum _ ht using 1
    funext i
    simp [term,div_eq_mul_inv,mul_comm]
  · simpa [term,div_eq_mul_inv,mul_comm] using h.moment ht
  · exact (mul_div_cancel_right₀ _ (exp_pos _).ne').symm

end
end UnsolvedTargets.BFSS
