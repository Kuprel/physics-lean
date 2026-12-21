import math.WordFactorial
import math.AnalyticOrbit

/-!
# A common convergence radius for the factorial estimates

The geometric bound after division by n! allows any fixed shift of
the sequence. The radius is independent of the degree and all norms
of the initial word.
-/
namespace Theory.WordWeights
noncomputable section
set_option autoImplicit false
open AnalyticOrbit

def radius (C : ℝ) := (8*(1+C))⁻¹

theorem radius_pos {C : ℝ} (h : 0 ≤ C) : 0 < radius C := by unfold radius; positivity

theorem control {C : ℝ} (h : 0 ≤ C) : radius C * 4 * C < 1 := by
  rw [radius,mul_assoc,inv_mul_lt_iff₀ (by positivity)]
  linarith

def growth (k : ℕ) : ℝ := 4^k * k.factorial

theorem scale_le (k n : ℕ) : scale (k+n) ≤ growth k * growth n := by
  apply (mul_le_mul_of_nonneg_left (factor_bound k n)
    (by positivity : (0:ℝ) ≤ 2^(k+n))).trans_eq
  rw [growth,growth,pow_add,← show (2:ℝ)^2 = 4 by norm_num,← pow_mul,← pow_mul]
  rw [mul_comm 2 k,mul_comm 2 n,pow_mul,pow_mul]
  ring

theorem majorant {C W : ℝ} (h : 0 ≤ C) (l : 0 ≤ W) (k n j : ℕ) :
    coeff (radius C) n * (scale (k+(n+j)) * C^(n+j) * W) ≤
      (radius C*4*C)^n * (growth (k+j)*C^j*W) := by
  have a := radius_pos h
  have b : scale (k+(n+j)) ≤ growth (k+j) * growth n := by
    rw [show k+(n+j) = k+j+n by omega]
    exact scale_le _ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (pow_nonneg h (n+j))) l)
      (by unfold coeff; positivity : 0 ≤ coeff (radius C) n)).trans_eq
  rw [coeff,show growth n = 4^n * (n.factorial:ℝ) from rfl,pow_add C,mul_pow,mul_pow]
  field_simp

theorem regular {H : Type} [NormedAddCommGroup H] {C W : ℝ} {v : ℕ → H} {k : ℕ}
    (h : 0 ≤ C) (l : 0 ≤ W)
    (a : ∀ n, ‖v n‖ ≤ scale (k+n) * C^n * W) :
    Regular (radius C) v := by
  intro j
  have r := radius_pos h
  have g := summable_geometric_of_lt_one (by positivity) (control h)
  apply Summable.of_nonneg_of_le _ _ (g.mul_right (growth (k+j)*C^j*W))
  · intro n
    unfold coeff
    positivity
  intro n
  exact (mul_le_mul_of_nonneg_left (a (n+j))
    (by unfold coeff; positivity : 0 ≤ coeff (radius C) n)).trans (majorant h l k n j)

end
end Theory.WordWeights
