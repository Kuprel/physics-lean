import math.EventCubicCorrection
import math.EventAlteredHalo

/-!
# Stability of the energy inequality with a cubic correction

Arbitrary small first-derivative errors would not suffice at
a point of equality. In the chosen subspace the correction to
the inequality is at most a known constant times displacement
squared, which is absorbed even at the limiting profile.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

def Allowed (f : jets 20) := ∀ r ∈ window 20, 0 ≤ factorAt f r + (r^3+r)*(f.val r).2

theorem Allowed.isolated {f : jets 20} (a : Allowed f) (h : Mild f) : Clocks.Isolated (halo h) := by
  refine ⟨Halo.admissible.smooth,?_,finiteness h⟩
  intro r p
  by_cases w : r ∈ window 20
  · apply room _ w (h.upper w)
    have q := h.good r
    have l := radial_pos p
    change (-Halo.e r/r)/factorAt f r^2 - Halo.d r*(f.val r).2/factorAt f r^3 ≤ 0
    rw [Halo.d,Halo.e]
    field_simp
    linarith only [a r w]
  have e := outside h w
  simp only [Factor.density,Factor.transverse,Factor.pressure,e.1,e.2]
  exact Halo.dominant r p

namespace Saturation

theorem residual {t a d : ℝ} (h : |t| ≤ 1) (x : |a| ≤ 1/50000) (y : |d| ≤ 1/50000) :
    -1 ≤ t*a+P t*(3*a+t*d) := by
  have c : |t*a| ≤ 1/50000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans x
  have k : |t*d| ≤ 1/50000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans y
  have u : -(4/50000) ≤ 3*a+t*d := by linarith only [(abs_le.mp x).1,(abs_le.mp k).1]
  obtain ⟨v,w⟩ := rangeP h
  linarith only [(abs_le.mp c).1,w,mul_le_mul_of_nonneg_left u v.le]

theorem stable (n : ℕ) {g : jets 20} (h : ‖onWindow 20 g‖ ≤ 1/50000) :
    Allowed (profile n + cube g) := by
  intro r w
  have z : |r-20| ≤ 1 := abs_le.mpr ⟨by linarith only [w.1],by linarith only [w.2]⟩
  have v := residual z ((control g r).1.trans h) ((control g r).2.trans h)
  rw [P,add_sub_cancel] at v
  change 0 ≤ 1+(((profile n).val r).1+((cube g).val r).1) +
    (r^3+r)*(((profile n).val r).2+((cube g).val r).2)
  rw [third]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg (r-20)),quadratic n z]

theorem tiny {g : jets 20} {δ : ℝ} (v : ‖onWindow 20 g‖ < δ) (r : ℝ) :
    |((cube g).val r).1| < δ := by
  by_cases w : r ∈ window 20
  · have z : |r-20| ≤ 1 := abs_le.mpr ⟨by linarith only [w.1],by linarith only [w.2]⟩
    rw [third,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) z)).trans_lt
      ((control g r).1.trans_lt v)
  have d := (norm_nonneg _).trans_lt v
  simp [(cube g).property.2.2 r w,d]

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
