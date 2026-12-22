import math.ConicalClockExample

/-!
# A deterministic tolerance for three clock readings

Each true probability can differ from its displayed value by one
part in a thousand of the displayed value, independently. No error
distribution is assumed. The numerical bounds below are rational.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false

theorem invert {x y : ℝ} (h : 0 < x) (e : |y-x| ≤ x/1000) :
    1000/(1001*x) ≤ y⁻¹ ∧ y⁻¹ ≤ 1000/(999*x) := by
  rw [abs_le] at e
  have z : 0 < y := by linarith
  rw [← one_div,div_le_div_iff₀ (by positivity) z,div_le_div_iff₀ z (by positivity)]
  constructor <;> linarith

theorem encloses {x y z c p q : ℝ} (hc : 0 < c) (o : |q| ≤ p)
    (w : ∀ r, model x y z r = c*((r^2-p^2)*(r^2-q^2)))
    (b : model x y z (47/2) < 0) (d : 0 < model x y z (49/2)) :
    47/2 < p ∧ p < 49/2 := by
  rw [w,← mul_zero c,mul_lt_mul_iff_right₀ hc] at b
  rw [w,← mul_zero c,mul_lt_mul_iff_right₀ hc] at d
  have h : q^2 ≤ p^2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg _) o 2
  have g : 0 ≤ p := (abs_nonneg _).trans o
  have a : (47/2:ℝ)^2 < p^2 := by
    by_contra! t
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr (h.trans t)))) b
  have k : (47/2:ℝ)^2 > q^2 := by
    by_contra! t
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (t.trans h)) (sub_nonpos.mpr t))) b
  have e : 0 < (49/2:ℝ)^2-p^2 :=
    pos_of_mul_pos_left d (by linarith)
  constructor <;> nlinarith

end
end Theory.ThermalSphere.Clocks
