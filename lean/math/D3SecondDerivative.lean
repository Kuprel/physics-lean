import math.D3Detector

/-!
# Two center rises cost two powers of the height

Moving each rise by integration by parts removes it from
the incoming configuration. The outgoing constraint kills
the derivatives on the remaining polynomial.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Husimi
open scoped ComplexConjugate

variable {N l r : ℕ} {y : ℝ}

theorem offset_bound (h : l+1 ≤ r) : ‖(l:ℂ)+1-r‖ ≤ r := by
  have d : (l:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast h
  rw [← Nat.cast_succ,← Complex.ofReal_natCast,← Complex.ofReal_natCast r,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Nat.cast_succ,abs_of_nonpos (sub_nonpos.mpr d)]
  linarith [Nat.cast_nonneg (α := ℝ) l]

theorem slope_bound (h : l+1 ≤ r) (hy : 0 < y) (z : ℂ) :
    ‖slope l r y z‖ ≤ 2 * r * y^l := by
  rw [Husimi.slope,two_mul,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact add_le_add (mul_le_mul (offset_bound h) (filter_bound (by omega : l ≤ r) hy z)
    (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left
      (filter_bound (by omega : l ≤ r+1) hy z) (by positivity))

def secondSlope (l r : ℕ) (y : ℝ) (z : ℂ) :=
  ((l:ℂ)+1+1-r) * slope l r y z + r * slope l (r+1) y z

theorem second_bound (h : l+2 ≤ r) (hy : 0 < y) (z : ℂ) :
    ‖secondSlope l r y z‖ ≤ 4 * r * ((r:ℝ)+1) * y^l := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_natCast,← Nat.cast_succ]
  refine (add_le_add (mul_le_mul (offset_bound h) (slope_bound (by omega : l+1 ≤ r) hy z)
    (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left
      (slope_bound (by omega : l+1 ≤ r+1) hy z) (by positivity))).trans ?_
  push_cast
  nlinarith [show 0 ≤ (r:ℝ) * y^l by positivity]

theorem double_sensor (h : l+2 ≤ r) (hy : 0 < y) (b : Table N) (w : constrained N) :
    sensor (filterMode (l+2) r y) (rise N 1 (rise N 1 b)) w.val =
      sensor (secondSlope l r y) b w.val := by
  rw [sensor_rise (filter_derivatives h hy)]
  unfold Husimi.slope
  rw [sensor_mix (filter_test (by omega : l+1 ≤ r) hy) (filter_test (by omega : l+1 ≤ r+1) hy),
    sensor_rise (filter_derivatives (by omega : l+1 ≤ r) hy),
    sensor_rise (filter_derivatives (by omega : l+1 ≤ r+1) hy)]
  unfold secondSlope
  rw [sensor_mix (slope_test (by omega : l+1 ≤ r) hy) (slope_test (by omega : l+1 ≤ r+1) hy),
    Nat.cast_succ]

end
end Theory.Giant.Sea
