import math.D3OneHole
import math.D3CenterError

/-!
# The first correction to a measured column

The term with exactly one collective rise reads the first derivative
of the cutoff. The same orbital occurs in both averages.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Husimi
open scoped ComplexConjugate

def correction (N k q r : ℕ) (y : ℝ) : ℝ :=
  ((q:ℝ)-r) * Husimi.average (N-k+q) r y + r * Husimi.average (N-k+q) (r+1) y

def gain (N k q r : ℕ) (y : ℝ) : ℝ :=
  Husimi.average (N-k+q) r y + correction N k q r y / N

variable {N k q r : ℕ} {y : ℝ}

theorem correction_bound (h : q ≤ r) (hy : 0 < y) (N k : ℕ) :
    |correction N k q r y| ≤ 2 * r := by
  obtain ⟨a,b⟩ := average_bounds (N-k+q) r hy
  obtain ⟨c,d⟩ := average_bounds (N-k+q) (r+1) hy
  have e : (q:ℝ) ≤ r := by exact_mod_cast h
  rw [correction,abs_le]
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) a,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) c, mul_le_of_le_one_right
    (Nat.cast_nonneg (α := ℝ) r) b, mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) d]

variable [NeZero N]

theorem correction_sensor (h : k ≤ N) (d : q+1 ≤ k) (u : 0 < q) (v : q+1 ≤ r)
    (hy : 0 < y) :
    sensor (Husimi.slope q r y) (fall N 1 (columnTable N k h))
      (physical N (k-(q+1)) (by omega)).val =
      -(correction N k (q+1) r y:ℂ) * rawAmplitude N k (q+1) := by
  unfold Husimi.slope
  rw [sensor_mix (filter_test (by omega : q ≤ r) hy) (filter_test (by omega : q ≤ r+1) hy),
    next_sensor h d u (by omega : q ≤ r) hy,next_sensor h d u (by omega : q ≤ r+1) hy]
  simp only [map_sub,map_add,map_natCast,map_one,correction,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Nat.cast_succ,Complex.ofReal_one]
  ring

theorem leading_sensor (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) (v : q ≤ r) (hy : 0 < y) :
    sensor (filterMode q r y) (leading (columnTable N k h)) (physical N (k-q) (by omega)).val =
      (gain N k q r y:ℂ) * rawAmplitude N k q := by
  cases q with
  | zero => omega
  | succ q =>
    rw [leading,sensor_add (filter_test v hy),initial_sensor h d (by omega) v hy,sensor_scale,
      sensor_rise (filter_derivatives v hy),correction_sensor h d (by omega) v hy,
      gain,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_natCast]
    ring

end
end Theory.Giant.Sea
