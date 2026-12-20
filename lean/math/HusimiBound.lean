import math.HusimiBulk

/-!
# Pointwise Cauchy–Schwarz for the occupation

The norm bound is uniform in the point and particle number. This
gives a bounded observable on each completed relative Hilbert space.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open QuantumField FockSlice CompletedFock MatrixOscillator
open scoped InnerProductSpace
variable {n : ℕ} {p q : Fock (Fin n)}

theorem add_right (p q r : Fock (Fin n)) (z : ℂ) :
    symbol p (q+r) z = symbol p q z + symbol p r z := by
  simp only [symbol, atPoint, map_add, inner_add_right, add_mul, Finset.sum_add_distrib]

theorem scalar_right (p q : Fock (Fin n)) (c z : ℂ) :
    symbol p (c • q) z = c * symbol p q z := by
  simp only [symbol, atPoint, map_smul, inner_smul_right, mul_assoc, Finset.mul_sum]

theorem pairing_sq (p q : Fock (Fin n)) (z : ℂ) :
    ‖symbol p q z‖^2 ≤ density p z * density q z := by
  let a (i : Fin n) := ‖embed (slice i z p)‖
  let b (i : Fin n) := ‖embed (slice i z q)‖
  have hg : 0 < PlaneGaussian.gaussian z := Real.exp_pos _
  have h : ‖symbol p q z‖ ≤ (∑ i, a i * b i) * PlaneGaussian.gaussian z := by
    rw [symbol, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [atPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) hg.le
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, density, density, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ a b) (sq_nonneg _)

theorem contraction (hp : Alternating p) (hq : Alternating q) (z : ℂ) :
    ‖symbol p q z‖ ≤ ‖embed p‖ * ‖embed q‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (pairing_sq p q z).trans
    (mul_le_mul (exclusion hp z) (exclusion hq z) (nonneg q z) (sq_nonneg _))

end
end Theory.Husimi
