import math.TraceDomains
import math.TraceLadder

/-!
# Non-Gaussian correlations of the centered quadratic trace

The matrix Fock vacuum gives all radial moments by a finite product.
For the word with two annihilations followed by two creations the
connected four-point function is 16(n²−1), on both sides.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CompletedFock MvPolynomial FieldGraph
open scoped InnerProductSpace

def moment (n k : ℕ) : ℂ :=
  ⟪embed (matrixPower n 2 ^ k), embed (matrixPower n 2 ^ k)⟫_ℂ

theorem moment_zero (n : ℕ) : moment n 0 = 1 := by rw [moment, pow_zero, vacuum, map_one]

variable {n : ℕ} [NeZero n]

theorem moment_succ (k : ℕ) : moment n (k+1) = (ladderStep n k : ℂ) * moment n k := by
  unfold moment
  conv_lhs => lhs; rw [pow_succ']
  rw [lower_adjoint (e := Prod.swap) (fun _ => rfl) (matrix_homogeneous n 2), lower_power,
    map_smul, inner_smul_right]

theorem moment_product (k : ℕ) :
    moment n k = ∏ j ∈ Finset.range k, (ladderStep n j : ℂ) := by
  induction k with
  | zero => simp [moment_zero]
  | succ k ih => rw [moment_succ, ih, Finset.prod_range_succ, mul_comm]

def up (h : 2 ≤ n) : Letter n := (⟨0,by omega⟩,true)
def down (h : 2 ≤ n) : Letter n := (⟨0,by omega⟩,false)

variable (h : 2 ≤ n)

omit [NeZero n] in
theorem create_poly (w : List (Letter n)) :
    matrixWord (up h :: w) = matrixPower n 2 * matrixWord w := rfl

omit [NeZero n] in
theorem annihilate_poly (w : List (Letter n)) :
    matrixWord (down h :: w) = lower Prod.swap 2 (matrixPower n 2) (matrixWord w) := rfl

omit [NeZero n] in
theorem create_power (k : ℕ) :
    matrixWord (List.replicate k (up h)) = matrixPower n 2 ^ k := by
  induction k with
  | zero => simp [matrixWord]
  | succ k ih => rw [List.replicate_succ, create_poly, ih, pow_succ']

theorem moment_word (k : ℕ) :
    value matrixState (List.replicate k (down h) ++ List.replicate k (up h)) = moment n k := by
  have e := (matrix_core n).gram (List.replicate k (up h)) (List.replicate k (up h))
  rw [List.reverse_replicate, List.map_replicate, show flip (up h) = down h by rfl] at e
  rw [← e]
  change ⟪embed (matrixWord _), embed (matrixWord _)⟫_ℂ = _
  rw [create_power]
  rfl

theorem constant_power (n : ℕ) : constantCoeff (matrixPower n 2) = 0 := by
  rw [← restrict_constant, restrict_power]
  simp [particlePower, mean]

theorem vacuum_word (w : List (Letter n)) :
    value matrixState w = constantCoeff (matrixWord w) := vacuum _

theorem centered :
    value matrixState [up h] = 0 ∧ value matrixState [down h] = 0 := by
  rw [vacuum_word, vacuum_word, create_poly, annihilate_poly, matrixWord, lower_vacuum,
    mul_one, constant_power, map_zero]
  exact ⟨rfl, rfl⟩

theorem two_point : value matrixState [down h, up h] = 2 * (adjointDim n : ℂ) := by
  change value matrixState (List.replicate 1 (down h) ++ List.replicate 1 (up h)) = _
  rw [moment_word, moment_succ, moment_zero]
  simp [ladderStep]

theorem four_point :
    value matrixState [down h, down h, up h, up h] =
      8 * (adjointDim n : ℂ) * (adjointDim n + 2) := by
  change value matrixState (List.replicate 2 (down h) ++ List.replicate 2 (up h)) = _
  rw [moment_word, moment_succ 1, moment_succ, moment_zero]
  simp [ladderStep]
  ring

def connected (F : List (Letter n) → ℂ) : ℂ :=
  F [down h, down h, up h, up h] - F [down h, down h] * F [up h, up h] -
    F [down h, up h] * F [down h, up h] - F [down h, up h] * F [down h, up h]

theorem matrix_connected :
    connected h (value matrixState) = 16 * (adjointDim n : ℂ) := by
  have e : value matrixState [up h, up h] = 0 := by
    rw [vacuum_word, create_poly, map_mul, constant_power, zero_mul]
  rw [connected, four_point, two_point, e]
  ring

theorem fermion_connected :
    connected h (value particleState) = 16 * (adjointDim n : ℂ) := by
  rw [← show value matrixState = value (particleState (n := n)) from funext correlations]
  exact matrix_connected h

omit [NeZero n] in
theorem dim_min (h : 2 ≤ n) : 3 ≤ adjointDim n := by
  unfold adjointDim
  have : 2^2 ≤ n^2 := Nat.pow_le_pow_left h 2
  omega

theorem non_gaussian :
    connected h (value matrixState) ≠ 0 ∧ connected h (value particleState) ≠ 0 := by
  have hd := dim_min h
  rw [matrix_connected, fermion_connected]
  have e : (adjointDim n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨mul_ne_zero (by norm_num) e, mul_ne_zero (by norm_num) e⟩

end
end Theory.MatrixOscillator
