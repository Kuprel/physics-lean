import math.ThermalEntropy
import math.ThermalShift

/-! # Rotating example in circumference units -/
namespace CheckThermalEntropy
noncomputable section
set_option autoImplicit false
open Real Filter Topology Theory Theory.ThermalCircle

theorem units : newton 48 16 = 1 := by norm_num [newton]

theorem radii_example :
    BTZQuotient.Radii 16 1 (mass 16 4 1) (angular 4 1) 24 8 := by
  constructor <;> norm_num [mass,angular]

theorem escape (r : ℝ) :
    BTZQuotient.Escapes 16 1 (5/16) 3 r ↔ 24 < r := by
  have a := radii_example.escape_iff (r := r) (by norm_num) (by norm_num)
  norm_num [mass,angular] at a
  exact a

theorem count :
    Tendsto (logCount (by decide : 0 < 48) 4 1) atTop (𝓝 (12*π)) := by
  have a := (microscopic (by decide : 0 < 48) (by norm_num : (0:ℝ) < 4) one_pos).2
  rw [growth,show (↑(48:ℕ):ℝ)*4/12 = 4^2 by norm_num,
    show (↑(48:ℕ):ℝ)*1/12 = 2^2 by norm_num,
    Real.sqrt_sq (by norm_num),Real.sqrt_sq (by norm_num),
    show 2*π*(4+2) = 12*π by ring] at a
  exact a

theorem heat : BTZHeat.thermal 16 1 24 8 = 12 * π := by
  rw [BTZHeat.circumference (by norm_num) (by norm_num) (by norm_num)]
  ring

#print axioms ising
#print axioms shifts
#print axioms product_trace
#print axioms microscopic
#print axioms calibration
#print axioms BTZHeat.circumference
#print axioms agreement
#print axioms escape_iff_count
#print axioms black_hole
#print axioms count
#print axioms heat
#print axioms escape

end
end CheckThermalEntropy
