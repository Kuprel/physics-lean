import math.HusimiExclusion

/-!
# Finite particle number and a black-and-white boundary

For a normalized alternating polynomial with at least one particle,
the one-body Husimi density is strictly below one away from the
origin. Its total mass forces a gray region of positive measure.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MeasureTheory CompletedFock QuantumField
open MatrixOscillator (Alternating)
open Real (pi)

variable {n : ℕ} {p : Fock (Fin n)}

theorem kernel_lt {z : ℂ} (hz : z ≠ 0) (d : ℕ) :
    kernelNorm z d < Real.exp (‖z‖^2) := by
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (sq_nonneg ‖z‖) (d+1+1))
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (div_pos (pow_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _)))

theorem strict (hp : Alternating p) (hu : ‖embed p‖ = 1) {z : ℂ} (hz : z ≠ 0) :
    density p z < 1 := by
  rw [density, PlaneGaussian.gaussian, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_one (Real.exp_pos _)]
  have e := eval_bound hp z
  rw [hu, one_pow, mul_one] at e
  exact e.trans_lt (kernel_lt hz _)

theorem charge (hu : ‖embed p‖ = 1) : (∫ z, density p z) / pi = n := by
  rw [mass, Fintype.card_fin, hu, one_pow, mul_one, mul_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]

theorem gray [NeZero n] (hp : Alternating p) (hu : ‖embed p‖ = 1) :
    0 < volume {z | 0 < density p z ∧ density p z < 1} := by
  by_contra! h
  have a : ∀ᵐ z : ℂ, ¬ (0 < density p z ∧ density p z < 1) :=
    ae_iff.mpr (by simpa using h)
  have zero : density p =ᵐ[volume] fun _ => 0 := by
    filter_upwards [a, Measure.ae_ne volume (0:ℂ)] with z b hz
    exact (nonneg p z).eq_or_lt.resolve_right (fun t => b ⟨t,strict hp hu hz⟩) |>.symm
  have m := charge hu
  rw [integral_congr_ae zero, integral_zero, zero_div] at m
  exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) m.symm

end
end Theory.Husimi
