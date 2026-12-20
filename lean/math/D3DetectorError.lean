import math.D3DetectorGain
import math.D3SecondDerivative
import math.D3Retention

/-!
# Error in a finite-height transition

The error is uniform in the column charge. Keeping the radius fixed
in the rescaled droplet chart makes it two powers of √N smaller
than the scale of a light insertion.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Husimi

variable {N k q r : ℕ} {y : ℝ} [NeZero N]

theorem signal_boundary (h : k ≤ N) :
    ‖signal N (physical N k h).val‖ = ‖boundary N k h‖ := by
  rw [boundary,← physical_image,← unitary_image,LinearIsometryEquiv.norm_map]
  rfl

theorem column_bound (h : k ≤ N) (u : 2 ≤ k) :
    ‖signal N (columnTable N k h)‖ ≤ 2 * ‖boundary N k h‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [column_norm,mul_pow,boundary_norm,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith [third u h])

def detectorError (q : ℕ) (y : ℝ) :=
  32 * ((q:ℝ)+2) * ((q:ℝ)+3) * y^(q-2)

theorem measured_error (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) (hy : 0 < y) :
    ‖measured N k q h y - (gain N k q (q+2) y:ℂ) * rawAmplitude N k q‖ ≤
      detectorError q y * (‖boundary N (k-q) (by omega)‖ * ‖boundary N k h‖) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' u
  obtain ⟨b,e,t⟩ := center_error h (by omega)
  have a : l+2 ≤ l+2+2 := by omega
  rw [← sensor_measured h _ hy,e,sensor_add (filter_test a hy),
    leading_sensor h d u a hy,add_sub_cancel_left,double_sensor a hy]
  refine (sensor_bound _ _ (second_bound a hy)).trans ?_
  rw [signal_boundary,mul_assoc _ (N:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (t.trans (mul_le_mul_of_nonneg_left (column_bound h (by omega)) (by norm_num)))
      (by positivity)) (norm_nonneg _)) ?_
  rw [detectorError,Nat.add_sub_cancel]
  push_cast
  exact le_of_eq (by ring)

end
end Theory.Giant.Sea
