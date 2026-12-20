import math.TraceWords
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Quadratic invariant and trace constraint

The adjoint of the quadratic trace acts on a singlet as the full
matrix Laplacian. The derivative in the scalar direction vanishes.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock Matrix
open scoped InnerProductSpace

variable {n : ℕ}

theorem linear_trace (n : ℕ) : powerTrace n 1 = ∑ i : Fin n, X (i,i) := by
  rw [powerTrace, pow_one]
  rfl

theorem square_trace (n : ℕ) : powerTrace n 2 = ∑ a : Entry n, X a * X a.swap := by
  rw [powerTrace, sq, trace, Fintype.sum_prod_type]
  simp [generic, Matrix.mul_apply]

def scalarD (f : Poly (Entry n)) := ∑ i : Fin n, pderiv (i,i) f

theorem scalarD_mul (f g : Poly (Entry n)) :
    scalarD (f * g) = scalarD f * g + f * scalarD g := by
  simp only [scalarD, pderiv_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

theorem scalarD_X (i j : Fin n) :
    scalarD (X (i,j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [scalarD, pderiv_X, Pi.single_apply]
  · have e (k : Fin n) : (i,j) ≠ (k,k) := by grind
    simp [scalarD, pderiv_X_of_ne (e _), h]

theorem scalarD_trace (n : ℕ) : scalarD (powerTrace n 1) = n := by
  rw [linear_trace, scalarD]
  simp [map_sum, pderiv_X, Pi.single_apply]

theorem scalarD_center [NeZero n] (f : Poly (Entry n)) :
    scalarD (center n f) = 0 := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  induction f using MvPolynomial.induction_on with
  | C a => simp [center, scalarD]
  | add f g hf hg =>
    rw [map_add]
    simp only [scalarD, map_add, Finset.sum_add_distrib] at hf hg ⊢
    rw [hf, hg, add_zero]
  | mul_X f a hf =>
    obtain ⟨i,j⟩ := a
    rw [map_mul, scalarD_mul, hf, zero_mul, zero_add, center, aeval_X]
    suffices e : scalarD (X (i,j) - if i = j then C ((n:ℂ)⁻¹) * powerTrace n 1 else 0) = 0 by
      rw [e, mul_zero]
    have e (p q : Poly (Entry n)) : scalarD (p-q) = scalarD p - scalarD q := by
      simp only [scalarD, map_sub, Finset.sum_sub_distrib]
    rw [e, scalarD_X]
    split
    · rw [scalarD_mul, scalarD_trace, show scalarD (C ((n:ℂ)⁻¹)) = 0 by simp [scalarD],
        zero_mul, zero_add, ← map_natCast (C (σ := Entry n) (R := ℂ)), ← map_mul, inv_mul_cancel₀ h,
        map_one, sub_self]
    · simp [scalarD]

theorem scalarD_zero [NeZero n] {f : Poly (Entry n)} (hf : f ∈ singlets n) :
    scalarD f = 0 := by rw [← projection hf, scalarD_center]

theorem quadratic (n : ℕ) [NeZero n] :
    matrixPower n 2 = powerTrace n 2 - C ((n:ℂ)⁻¹) * (powerTrace n 1)^2 := by
  apply read_ext
  intro A
  rw [matrixPower, read_center, read_powerTrace, map_sub, read_powerTrace, map_mul, read_C,
    map_pow, read_powerTrace, pow_one, remove, sq, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub, trace_sub,
    trace_smul, trace_smul, trace_smul, trace_one, sq A]
  simp only [smul_eq_mul, Fintype.card_fin]
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  ring

theorem linear_pair (p q : Poly (Entry n)) :
    ⟪embed (powerTrace n 1 * p), embed q⟫_ℂ = ⟪embed p, embed (scalarD q)⟫_ℂ := by
  rw [linear_trace, Finset.sum_mul, scalarD, map_sum, map_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun _ _ => ladder_adjoint _ _ _

theorem square_pair (p q : Poly (Entry n)) :
    ⟪embed (powerTrace n 2 * p), embed q⟫_ℂ = ⟪embed p, embed (lap Prod.swap q)⟫_ℂ := by
  rw [square_trace, Finset.sum_mul, lap_apply, map_sum, map_sum, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (X a), mul_assoc]
  exact (ladder_adjoint a.swap _ _).trans (ladder_adjoint a _ _)

theorem lower_square [NeZero n] {q : Poly (Entry n)} (hq : q ∈ singlets n) :
    lower Prod.swap 2 (matrixPower n 2) q = lap Prod.swap q := by
  have e (p : Poly (Entry n)) :
      ⟪embed p, embed (lower Prod.swap 2 (matrixPower n 2) q)⟫_ℂ =
      ⟪embed p, embed (lap Prod.swap q)⟫_ℂ := by
    rw [← lower_adjoint (e := Prod.swap) (fun _ => rfl) (matrix_homogeneous n 2),
      quadratic, sub_mul, map_sub, inner_sub_left, square_pair, sq, mul_assoc (C _),
      ← MvPolynomial.smul_eq_C_mul, map_smul, inner_smul_left, mul_assoc, linear_pair,
      scalarD_zero hq, map_zero, inner_zero_right, mul_zero, sub_zero]
  apply MvPolynomial.ext
  intro s
  have h := e (monomial s 1)
  rw [against_monomial, against_monomial, star_one, mul_one] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (weight_pos s).ne') h

end
end Theory.MatrixOscillator
