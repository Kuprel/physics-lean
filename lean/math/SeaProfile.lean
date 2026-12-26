import math.HusimiExclusion
import math.OscillatorUnitary
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The filled vacuum as a disk with a smooth edge

Evaluating one coordinate changes a row in the Slater determinant.
Cramer's identity sums the overlaps with the occupied orbitals, so the
density of the normalized state is a truncated exponential times the
Gaussian. This does not assume a continuum droplet approximation.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open FockSlice Husimi CompletedFock MvPolynomial Matrix
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

theorem degree_sea (i : Fin n) : (sea n).degreeOf i ≤ n-1 := by
  rw [sea, det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [← map_intCast (C : ℂ →+* Poly (Fin n))]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  simp only [orbitals, vandermonde_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · rw [Equiv.apply_symm_apply, degreeOf_X_self_pow]
    exact Nat.le_sub_one_of_lt (σ.symm i).isLt
  · intro j _ h
    exact degreeOf_X_pow_of_ne _ (fun e => h (σ.symm_apply_eq.mpr e).symm)
  · simp

def probe (n : ℕ) (z : ℂ) (j : Fin n) : Poly (Fin n) := C z ^ j.val

theorem slice_sea (z : ℂ) (i : Fin n) :
    slice i z (sea n) = (orbitals n)ᵀ.cramer (probe n z) i := by
  rw [sea, AlgHom.map_det, Matrix.cramer_transpose_apply]
  congr 1
  ext a b
  by_cases h : a = i
  · subst a
    simp [orbitals, vandermonde_apply, slice_X, probe]
  · simp [orbitals, vandermonde_apply, slice_X, h]

def weights (n : ℕ) (z : ℂ) (j : Fin n) : Poly (Fin n) :=
  C (conj z ^ j.val / j.val.factorial)

theorem evaluate_weights (n : ℕ) (z : ℂ) (i : Fin (n+1)) :
    (orbitals (n+1) *ᵥ weights (n+1) z) i = coherent i z n := by
  simp only [mulVec, dotProduct, weights, orbitals, vandermonde_apply, coherent,
    MvPolynomial.smul_eq_C_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun k => C (conj z ^ k / k.factorial) * (X i : Poly _) ^ k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem evaluate_probe (n : ℕ) (z : ℂ) :
    weights (n+1) z ⬝ᵥ probe (n+1) z = C (kernelNorm z n : ℂ) := by
  rw [← slice_coherent (0 : Fin (n+1)), coherent, map_sum]
  simp only [map_smul, map_pow, slice_X, ite_true]
  simp only [MvPolynomial.smul_eq_C_mul]
  exact Fin.sum_univ_eq_sum_range (fun k => C (conj z ^ k / k.factorial) * (C z : Poly _) ^ k) _

theorem sea_kernel (n : ℕ) (z : ℂ) :
    (∑ i, component i z n (sea (n+1))) = (kernelNorm z n : ℂ) • sea (n+1) := by
  simp_rw [component, slice_sea, ← evaluate_weights]
  change ((orbitals (n+1) *ᵥ weights (n+1) z) ⬝ᵥ
    (orbitals (n+1))ᵀ.cramer (probe (n+1) z)) = _
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_cramer, det_transpose,
    dotProduct_smul, evaluate_probe, smul_eq_mul, mul_comm, MvPolynomial.smul_eq_C_mul]
  rfl

theorem sea_evaluation (n : ℕ) (z : ℂ) :
    evaluation (sea (n+1)) z = kernelNorm z n * ‖embed (sea (n+1))‖^2 := by
  apply Complex.ofReal_injective
  have h := congrArg (fun p => ⟪embed p,embed (sea (n+1))⟫_ℂ) (sea_kernel n z)
  have e (i : Fin (n+1)) := reproduce i z n (sea (n+1)) (sea (n+1)) (degree_sea i)
  simp only [map_sum, sum_inner, map_smul, inner_smul_left, Complex.conj_ofReal,
    e, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal] at h
  simpa only [evaluation, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow] using h


/-- The vacuum profile in the unscaled plane. -/
def vacuumProfile (n : ℕ) := Husimi.density (unitFactor n • sea n)

theorem vacuum_formula (n : ℕ) (z : ℂ) :
    vacuumProfile n z =
      (∑ k ∈ Finset.range n, (‖z‖^2)^k / k.factorial) * Real.exp (-‖z‖^2) := by
  cases n with
  | zero => simp [vacuumProfile, density, evaluation]
  | succ n =>
    have e (w : ℂ) (p : Poly (Fin (n+1))) :
        evaluation (w • p) z = ‖w‖^2 * evaluation p z := by
      simp only [evaluation, map_smul, norm_smul, mul_pow, Finset.mul_sum]
    have h : ‖unitFactor (n+1)‖^2 * ‖embed (sea (n+1))‖^2 = 1 := by
      rw [← mul_pow, ← norm_smul]
      change ‖filled (n+1)‖^2 = _
      rw [norm_filled, one_pow]
    rw [vacuumProfile, density, e, sea_evaluation, mul_left_comm, h, mul_one]
    rfl

end
end Theory.MatrixOscillator
