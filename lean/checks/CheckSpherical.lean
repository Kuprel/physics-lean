import math.SphericalUnits

/-! # Four spacetime dimensions in arbitrary units -/
namespace CheckSpherical
set_option autoImplicit false
open Real Theory Theory.Spherical

theorem escape_at_twelve (r : ℝ) :
    Escapes (lengthMass 1 1 12) r ↔ 24 < r := by
  rw [escape one_pos one_pos (by norm_num)]
  norm_num [threshold]

theorem example_at_twelve :
    Unruh.kmsTemperature 1 1 (period 1 1 12) = 1/(96*π) ∧
    Schwarzschild.sphereArea 24 = 2304*π ∧ thermal 1 1 1 1 12 = 576*π := by
  rw [thermometer one_pos one_pos (by norm_num : (0:ℝ) < 12) one_pos
        ((regular one_pos one_pos (by norm_num)).mpr rfl),
      Schwarzschild.sphere_area, value one_pos one_pos (by norm_num) one_pos one_pos]
  constructor
  · ring
  constructor <;> ring

#print axioms Schwarzschild.ingoing_smooth_einstein
#print axioms maximum
#print axioms barrier
#print axioms escape_iff
#print axioms lapse_eq
#print axioms thermometer
#print axioms integrate
#print axioms schwarzschild
#print axioms Units.escape_invariant
#print axioms Units.readouts
#print axioms Units.natural_units
#print axioms escape_at_twelve
#print axioms example_at_twelve

end CheckSpherical
