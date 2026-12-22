import math.ConicalClockEntropy
import math.ConicalSimilarity
import math.ConicalExactExample

/-!
# Predicting a fourth clock before counting any states
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle.Exact (level)

theorem origin : outer 48 16 4 1 = 24 := by
  rw [outer,chiral,chiral,show 12*(4:ℝ)/↑(48:ℕ) = 1 by norm_num,
    show 12*(1:ℝ)/↑(48:ℕ) = (1/2)^2 by norm_num,sqrt_one,sqrt_sq (by norm_num)]
  norm_num

end
end Theory.ThermalSphere.Clocks
