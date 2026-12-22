import math.ChiralIntegrals

/-!
# Normalizing the light scalar in the linearized action

The two physical inputs are the overall coupling at unit radius
and the quadratic coefficient per unit harmonic norm, equations
(3.16) and (3.23) of https://arxiv.org/abs/hep-th/9806074. The
sphere norm is already integrated in overlap. Each unit three-sphere
has volume (2π)²/2 and the remaining circle has length 2π.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Real

def weight (N k : ℕ) : ℝ := 16*(N:ℝ)^2*k / ((k:ℝ)+1)^2
def scale (N k : ℕ) : ℝ := ((k:ℝ)+1)/(4*N*Real.sqrt k)

theorem nonzero_add (j r : ℕ) (h : 0 < r) : (j:ℂ)+r ≠ 0 := by
  exact_mod_cast (Nat.add_pos_right j h).ne'

variable {N k : ℕ}

theorem scale_sq (N k : ℕ) : scale N k ^ 2 = ((k:ℝ)+1)^2 / (16*(N:ℝ)^2*k) := by
  rw [scale,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow]
  norm_num

theorem scale_normalizes (hN : 0 < N) (hk : 0 < k) : scale N k ^ 2 * weight N k = 1 := by
  rw [scale_sq,weight]
  field_simp

end
end Theory.KaluzaKlein
