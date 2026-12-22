import math.BMNWrapRational
import physics.BMNWrapSum

/-!
# A single rational expression for truncation estimates
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

theorem charge_magnitude (m : ℕ) : -contribution m = magnitude ((m:ℝ)+1) := by
  rw [contribution,(single_charge (by simp : 1 ≤ (m:ℝ)+1)).value,mass_rational (by positivity)]

end
end Theory.PlaneWave.Wrapping
