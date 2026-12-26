import Mathlib
import math.Irreducible

/-!
# Decay at the midpoint of a complex strip

A quadratic multiplier transfers exponential bounds on finite
horizontal edges to the midpoint. Larger rectangles lose an
arbitrarily small amount in the exponential rate.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open Bornology Metric
variable {K a b r C : ℝ}

def rectangle (K : ℝ) := Ioo (-K) K ×ℂ Ioo 0 π

def barrier (K : ℝ) (z : ℂ) := 1 - (z * (z - π * Complex.I)) * (↑((K^2)⁻¹:ℝ) : ℂ)

theorem barrier_re (K : ℝ) (z : ℂ) :
    (barrier K z).re = 1 - (z.re^2 + z.im * (π-z.im))/K^2 := by
  simp only [barrier,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re]
  ring

theorem barrier_le (K : ℝ) {z : ℂ} (p : z.im ∈ Icc 0 π) :
    (barrier K z).re ≤ 1 := by
  rw [barrier_re]
  exact sub_le_self _ (div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg p.1 (sub_nonneg.mpr p.2))) (sq_nonneg _))

theorem barrier_edge (p : 0 < K) {z : ℂ} (h : z.im ∈ Icc 0 π)
    (e : z.re = -K ∨ z.re = K) : (barrier K z).re ≤ 0 := by
  have v : z.re^2 = K^2 := by rcases e with u|u <;> simp [u]
  rw [barrier_re,v,sub_nonpos,le_div_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))

end
end Theory.ChargeDecay
