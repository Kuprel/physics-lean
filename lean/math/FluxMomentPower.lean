import math.FluxMomentOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Normalized powers of the monomial transition

The measure can be arbitrary. Each ket can have its own nonzero
scale and phase. The same observable c z^q is used at both charges.
Its power cannot decrease as the initial exponent increases.
-/
namespace Theory.Droplet.SingleCoordinate
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

def pairing (μ : Measure ℂ) (m q : ℕ) (c a b : ℂ) :=
  ∫ z, conj (b * z^(m+q)) * (c * z^q) * (a * z^m) ∂μ

def signal (μ : Measure ℂ) (m q : ℕ) (c a b : ℂ) :=
  pairing μ m q c a b /
    (Real.sqrt ((‖a‖^2 * mass μ m) * (‖b‖^2 * mass μ (m+q))):ℂ)

variable {μ : Measure ℂ} {m q : ℕ} {a b a' b' : ℂ}

theorem pairing_eq (μ : Measure ℂ) (m q : ℕ) (c a b : ℂ) :
    pairing μ m q c a b = conj b * c * a * (mass μ (m+q):ℂ) := by
  have t (z : ℂ) : conj (b * z^(m+q)) * (c * z^q) * (a * z^m) =
      conj b * c * a * (radial (m+q) z:ℂ) := by
    rw [map_mul,map_pow,radial,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self,mul_pow,pow_add z]
    ring
  rw [pairing]
  simp_rw [t]
  rw [integral_const_mul,integral_complex_ofReal,mass]

theorem power (u : State μ m) (v : State μ (m+q)) (c : ℂ) (p : a ≠ 0) (r : b ≠ 0) :
    ‖signal μ m q c a b‖^2 = ‖c‖^2 * (mass μ (m+q) / mass μ m) := by
  have x := u.positive
  have y := v.positive
  rw [signal,pairing_eq,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    div_pow,sq_abs,Real.sq_sqrt (by positivity),abs_of_pos y]
  field_simp

theorem restriction (u : State μ m) (v : State μ (m+1)) (w : State μ (m+q))
    (x : State μ (m+q+1)) (c : ℂ) (pa : a ≠ 0) (pb : b ≠ 0)
    (pa' : a' ≠ 0) (pb' : b' ≠ 0) :
    ‖signal μ m q c a b‖^2 ≤ ‖signal μ (m+1) q c a' b'‖^2 := by
  rw [power u w c pa pb,power v (show State μ (m+1+q) by rwa [Nat.add_right_comm]) c pa' pb',
    Nat.add_right_comm m 1 q]
  exact mul_le_mul_of_nonneg_left (ordered u v w x) (sq_nonneg _)

end
end Theory.Droplet.SingleCoordinate
