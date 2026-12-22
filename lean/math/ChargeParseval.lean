import math.ChargeFourier
import Mathlib.Algebra.Order.Chebyshev

/-!
# Squared Fourier samples and collision counts

The total squared amplitude on the grid is the grid size times the
number of ordered pairs of states with the same joint charge. This
identity is phase independent whenever the phases are constant within
each charge sector and have modulus one.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges
open scoped Classical

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {δ : ℝ} {ρ : QuantumNumbers → ℂ}

theorem complex_square (z : ℂ) : (↑(‖z‖^2):ℂ) = z * star z := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem unit_phase {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [← complex_square,h]
  norm_num

theorem wave_star (x : Grid N) (q : QuantumNumbers) :
    star (wave x q) = wave x (-q) := by
  have e := unit_phase (wave_norm x q)
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
  rw [e,wave_pair,sub_self]
  simp [wave]

end
end Theory.ChargeGrowth
