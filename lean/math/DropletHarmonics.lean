import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Fourier planes at the circular droplet

The coordinates x,y are the real and imaginary components of
the coefficient of exp(-i q φ) in the squared radial function.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real intervalIntegral

def wave (q : ℕ) (x y t : ℝ) := 2*x*cos (q*t) + 2*y*sin (q*t)

theorem wave_cont (q : ℕ) (x y : ℝ) : Continuous (wave q x y) := by
  unfold wave
  fun_prop

theorem cycle_cos (n : ℤ) :
    (∫ t in (0:ℝ)..2*π, cos (n*t)) = if n = 0 then 2*π else 0 := by
  split
  · subst n
    simp [smul_eq_mul]
  next h =>
    have e : sin (n*(2*π)) = 0 := by
      apply sq_eq_zero_iff.mp
      have w := sin_sq_add_cos_sq (n*(2*π))
      rw [cos_int_mul_two_pi] at w
      linarith
    rw [integral_comp_mul_left cos (Int.cast_ne_zero.mpr h),integral_cos,
      mul_zero,e,sin_zero,sub_zero,smul_zero]

theorem cycle_sin (n : ℤ) : (∫ t in (0:ℝ)..2*π, sin (n*t)) = 0 := by
  by_cases h : n = 0
  · simp [h]
  rw [integral_comp_mul_left sin (Int.cast_ne_zero.mpr h),integral_sin,
    mul_zero,cos_int_mul_two_pi,cos_zero,sub_self,smul_zero]

theorem wave_mean {q : ℕ} (hq : 0 < q) (x y : ℝ) :
    (∫ t in (0:ℝ)..2*π, wave q x y t) = 0 := by
  have a := cycle_cos q
  have b := cycle_sin q
  simp only [Int.cast_natCast,Int.natCast_eq_zero,ite_eq_right hq.ne'] at a b
  unfold wave
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),integral_const_mul,integral_const_mul,
    a,b,mul_zero,mul_zero,add_zero]

theorem wave_product (q p : ℕ) (x y u v t : ℝ) :
    wave q x y t * wave p u v t =
      (2*(x*u+y*v)*cos (((q:ℤ)-p:ℤ)*t) + 2*(x*u-y*v)*cos (((q:ℤ)+p:ℤ)*t)) +
      (2*(y*u-x*v)*sin (((q:ℤ)-p:ℤ)*t) + 2*(y*u+x*v)*sin (((q:ℤ)+p:ℤ)*t)) := by
  unfold wave
  push_cast
  rw [add_mul (q:ℝ) p,sub_mul (q:ℝ) p,cos_add,cos_sub,sin_add,sin_sub]
  ring

theorem orthogonal {q p : ℕ} (hq : 0 < q) (x y u v : ℝ) :
    (∫ t in (0:ℝ)..2*π, wave q x y t * wave p u v t) =
      if q = p then 4*π*(x*u+y*v) else 0 := by
  simp_rw [wave_product]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (f := fun t => _ * cos _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (f := fun t => _ * sin _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,cycle_cos,cycle_sin,sub_eq_zero,
    Int.natCast_inj,ite_eq_right (by omega : (q:ℤ)+p ≠ 0)]
  split <;> ring

end
end Theory.Droplet.Edge
