import math.PairPauli
import math.Turns
import math.TwoQubitGroup

/-!
# Local changes of two qubits, and every density matrix is a state

This file is the second step of the pair part of the reconstruction of Masanes and Mueller
(New J. Phys. 13 (2011) 063001, arXiv:1004.1483, Section IV I, Theorem 6 and eq. (40)). In
Pauli coordinates `(x, y, T)` (`ThreeDimensions.blochPair`), it links the unitary changes of each
qubit to the rotations of each ball, and shows that every two-qubit state is reached from the
shared bit by mixtures and local rotations.

* `blochPair_local`: conjugation by `U ⊗ V`, with `U` and `V` unitary, acts on Pauli
  coordinates as `Turns.localPair A B` for two rotations `A` and `B`.
* `exists_unitary_of_rotations`: every pair of rotations arises this way (`SU(2)` covers the
  rotations of three dimensions).
* `localPair_qubitPairs`: local rotations keep the set of two-qubit states.
* `pure_eq_local_shared`: every pure state of two qubits is `(U ⊗ V) ρ (U ⊗ V)ᴴ` with `ρ` a
  pure state of the shared bit (the Schmidt form for two qubits).
* `qubitPairs_subset_of_pure_shared`: a convex set of triples that contains the pure states of
  the shared bit and is closed under local rotations contains every two-qubit state (Masanes
  and Mueller, Theorem 6, first paragraph). `qubitPairs_subset` is the same with the whole
  shared bit assumed.
* `qubitPairs_meets_pure_shared_hypotheses`, `qubitPairs_meets_lower_hypotheses`: the
  two-qubit states themselves meet those hypotheses.
* `extremePoints_qubitPairs`, `exists_unitary_mulVec`: the extreme two-qubit states are pure,
  and every pure state is `U e₀₀` for a unitary `U`. `blochPair_ketbra_mem_extremePoints`:
  the state "both qubits read 0" is an extreme point, so the first hypothesis can hold.

How the proofs differ from the paper. The rotation of conjugation by `U` is the matrix
`(1/2) re tr(σ_i U σ_j Uᴴ)`. It keeps lengths because it is multiplicative and sends `Uᴴ` to its
transpose. Its determinant is one because every unitary `U` is the square of a unitary `W`
(take half of each eigenvalue angle), so the determinant is a square. The covering of the
rotations uses Euler angles with three explicit 2 by 2 matrices. The Schmidt form is found
from the eigenvectors of `M Mᴴ`, where `M` is the vector `ψ` written as a 2 by 2 matrix; its two
weights may stay complex, since any such pair gives a point of the sphere of the shared bit.
Nothing is assumed; Masanes and Mueller are named only for comparison.
-/

namespace Theory.PairLocal

open Matrix ThreeDimensions TwoBits
open scoped Kronecker ComplexOrder
open Complex (I)
open ComplexConjugate

noncomputable section

/-! ## The Pauli matrices of one qubit -/

private theorem pauli_conjTranspose (i : Coord 2) : (pauli i)ᴴ = pauli i := by
  ext a b
  rcases i with ⟨⟨⟩⟩ | k
  · fin_cases a <;> fin_cases b <;> simp [pauli_pole, Qubit.σz]
  · fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [pauli_zero, pauli_one, Qubit.σx, Qubit.σy]

private theorem pauli_isHermitian (i : Coord 2) : (pauli i).IsHermitian :=
  pauli_conjTranspose i

private theorem pauli_trace (i : Coord 2) : (pauli i).trace = 0 := by
  rcases i with ⟨⟨⟩⟩ | k
  · simp [pauli_pole, Qubit.σz, Matrix.trace_fin_two]
  · fin_cases k <;> simp [pauli_zero, pauli_one, Qubit.σx, Qubit.σy, Matrix.trace_fin_two]

private theorem pauli_mul_trace (i j : Coord 2) :
    (pauli i * pauli j).trace = if i = j then 2 else 0 := by
  rcases i with ⟨⟨⟩⟩ | k <;> rcases j with ⟨⟨⟩⟩ | l
  · simp [pauli_pole, Qubit.σz, Matrix.trace_fin_two]
    norm_num
  · fin_cases l <;>
      simp [pauli_pole, pauli_zero, pauli_one, Qubit.σz, Qubit.σx, Qubit.σy, Matrix.trace_fin_two]
  · fin_cases k <;>
      simp [pauli_pole, pauli_zero, pauli_one, Qubit.σz, Qubit.σx, Qubit.σy, Matrix.trace_fin_two]
  · fin_cases k <;> fin_cases l <;>
      simp [pauli_zero, pauli_one, Qubit.σx, Qubit.σy, Matrix.trace_fin_two] <;> norm_num

/-- Every 2 by 2 matrix is half its trace times the identity plus the three Pauli matrices,
each weighted by half the trace of its product with the matrix. -/
private theorem expand_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = (M.trace / 2) • 1 + ∑ j, ((pauli j * M).trace / 2) • pauli j := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one, pauli_pole, Qubit.σx,
      Qubit.σy, Qubit.σz, Matrix.trace_fin_two, Matrix.mul_apply] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-! ## The rotation that conjugation by a 2 by 2 matrix makes -/

/-- The 3 by 3 real matrix whose entry `(i, j)` is half the real part of `tr(σ_i U σ_j Uᴴ)`.
For unitary `U` it is the rotation of the ball that conjugation by `U` makes (`conj_pauli`,
`blochRot_mem`). -/
private def blochRot (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Coord 2) (Coord 2) ℝ :=
  fun i j => (pauli i * U * pauli j * Uᴴ).trace.re / 2

/-- For unitary `U`, conjugating a Pauli matrix by `U` gives the Pauli matrices weighted by a
column of `blochRot U`. -/
private theorem conj_pauli {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (j : Coord 2) :
    U * pauli j * Uᴴ = ∑ i, ((blochRot U i j : ℝ) : ℂ) • pauli i := by
  have hM := expand_two (U * pauli j * Uᴴ)
  have htr : (U * pauli j * Uᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, pauli_trace]
  rw [htr, zero_div, zero_smul, zero_add] at hM
  refine hM.trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  have hH : (U * pauli j * Uᴴ).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose U (pauli_isHermitian j)
  have hreal : star (pauli i * (U * pauli j * Uᴴ)).trace =
      (pauli i * (U * pauli j * Uᴴ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, pauli_conjTranspose,
      Matrix.trace_mul_comm]
  have hz : (pauli i * (U * pauli j * Uᴴ)).trace =
      ((pauli i * U * pauli j * Uᴴ).trace.re : ℂ) := by
    rw [show pauli i * U * pauli j * Uᴴ = pauli i * (U * pauli j * Uᴴ) by
      simp only [Matrix.mul_assoc]]
    exact (Complex.conj_eq_iff_re.mp hreal).symm
  rw [hz, blochRot]
  push_cast
  ring

/-- If conjugation by `U` sends each Pauli matrix to the Pauli matrices weighted by a column
of `A`, then `blochRot U = A`. -/
private theorem blochRot_eq_of {U : Matrix (Fin 2) (Fin 2) ℂ} {A : Matrix (Coord 2) (Coord 2) ℝ}
    (h : ∀ j, U * pauli j * Uᴴ = ∑ i, ((A i j : ℝ) : ℂ) • pauli i) : blochRot U = A := by
  ext i j
  have htr : (pauli i * U * pauli j * Uᴴ).trace = 2 * A i j := by
    rw [show pauli i * U * pauli j * Uᴴ = pauli i * (U * pauli j * Uᴴ) by
      simp only [Matrix.mul_assoc], h j, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, pauli_mul_trace, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [blochRot, htr]
  simp

private theorem blochRot_mul (U : Matrix (Fin 2) (Fin 2) ℂ) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) : blochRot (U * V) = blochRot U * blochRot V := by
  ext i k
  have h1 : pauli i * (U * V) * pauli k * (U * V)ᴴ = pauli i * U * (V * pauli k * Vᴴ) * Uᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [blochRot, h1, conj_pauli hV k, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum, Finset.sum_div, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [blochRot]
  ring

private theorem blochRot_one : blochRot 1 = 1 := by
  ext i j
  simp only [blochRot, Matrix.mul_one, Matrix.conjTranspose_one, pauli_mul_trace,
    Matrix.one_apply]
  split_ifs <;> norm_num

private theorem blochRot_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    blochRot Uᴴ = (blochRot U)ᵀ := by
  ext i j
  simp only [blochRot, Matrix.transpose_apply, Matrix.conjTranspose_conjTranspose]
  have h : (pauli i * Uᴴ * pauli j * U).trace = (pauli j * U * pauli i * Uᴴ).trace :=
    calc (pauli i * Uᴴ * pauli j * U).trace = (U * (pauli i * Uᴴ * pauli j)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (U * pauli i * Uᴴ * pauli j).trace := by simp only [Matrix.mul_assoc]
      _ = (pauli j * (U * pauli i * Uᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (pauli j * U * pauli i * Uᴴ).trace := by simp only [Matrix.mul_assoc]
  rw [h]

private theorem blochRot_orthogonal {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    (blochRot U)ᵀ * blochRot U = 1 := by
  rw [← blochRot_conjTranspose, ← blochRot_mul _ hU, hU, blochRot_one]

/-- Every unitary 2 by 2 matrix is the square of a unitary matrix. Write `U = exp(i S)` with
`S` Hermitian and take the square root eigenvalue by eigenvalue. -/
private theorem exists_sqrt {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ, Wᴴ * W = 1 ∧ W * W = U := by
  have hUmem : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := ⟨hU, mul_eq_one_comm.mp hU⟩
  obtain ⟨S, hS, hexp⟩ := TwoQubitGroup.exists_hermitian_log hUmem
  rw [TwoQubitGroup.exp_smul_hermitian hS I] at hexp
  set V : Matrix (Fin 2) (Fin 2) ℂ := (hS.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hV1 : V * star V = 1 := TwoQubitGroup.eigenvectorUnitary_mul_star hS
  have hV2 : star V * V = 1 := mul_eq_one_comm.mp hV1
  set d : Fin 2 → ℂ := fun j => Complex.exp (I * hS.eigenvalues j / 2)
  refine ⟨V * diagonal d * star V, ?_, ?_⟩
  · have hd : (diagonal d)ᴴ * diagonal d = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      simp only [d, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      rw [← Complex.exp_zero]
      congr 1
      simp [Complex.conj_ofReal, map_ofNat]
      ring
    have hWH : (V * diagonal d * star V)ᴴ = V * (diagonal d)ᴴ * star V := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hWH]
    calc V * (diagonal d)ᴴ * star V * (V * diagonal d * star V)
        = V * ((diagonal d)ᴴ * (star V * V) * diagonal d) * star V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV2, Matrix.mul_one, hd, Matrix.mul_one, hV1]
  · rw [← hexp]
    calc V * diagonal d * star V * (V * diagonal d * star V)
        = V * (diagonal d * (star V * V) * diagonal d) * star V := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hV2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2
          funext j
          simp only [d, ← Complex.exp_add]
          congr 1
          ring_nf

/-- For unitary `U`, `blochRot U` is a rotation of the ball. -/
private theorem blochRot_mem {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    blochRot U ∈ Turns.rotationsThree := by
  have horth := blochRot_orthogonal hU
  show blochRot U ∈ Matrix.specialOrthogonalGroup (Coord 2) ℝ
  rw [Turns.mem_rotations_iff']
  refine ⟨mul_eq_one_comm.mp horth, ?_⟩
  obtain ⟨W, hW, rfl⟩ := exists_sqrt hU
  have hdet := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, blochRot_mul _ hW,
    Matrix.det_mul] at hdet
  rw [blochRot_mul _ hW, Matrix.det_mul]
  have h0 : 0 ≤ (blochRot W).det * (blochRot W).det := mul_self_nonneg _
  exact (pow_eq_one_iff_of_nonneg h0 two_ne_zero).mp (by rw [sq]; exact hdet)

/-! ## Local changes of a pair -/

private theorem localPair_apply (A B : Matrix (Coord 2) (Coord 2) ℝ) (ω : Pair 2) :
    Turns.localPair A B ω = (A *ᵥ ω.1, B *ᵥ ω.2.1, A * ω.2.2 * Bᵀ) := rfl

private theorem trace_conj_kronecker (U V A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ * (A ⊗ₖ B)).trace =
      (ρ * ((Uᴴ * A * U) ⊗ₖ (Vᴴ * B * V))).trace := by
  calc ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ * (A ⊗ₖ B)).trace
      = (ρ * ((U ⊗ₖ V)ᴴ * (A ⊗ₖ B) * (U ⊗ₖ V))).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (U ⊗ₖ V)]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]

private theorem adj_pauli {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (i : Coord 2) :
    Uᴴ * pauli i * U = ∑ j, ((blochRot U i j : ℝ) : ℂ) • pauli j := by
  have hU' : Uᴴᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  have h := conj_pauli hU' i
  rw [Matrix.conjTranspose_conjTranspose, blochRot_conjTranspose] at h
  exact h

private theorem re_trace_sum_left (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c : Coord 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρ * ((∑ j, ((c j : ℝ) : ℂ) • pauli j) ⊗ₖ B)).trace.re =
      ∑ j, c j * (ρ * (pauli j ⊗ₖ B)).trace.re := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
    Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

private theorem re_trace_sum_right (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (d : Coord 2 → ℝ) :
    (ρ * (A ⊗ₖ ∑ l, ((d l : ℝ) : ℂ) • pauli l)).trace.re =
      ∑ l, d l * (ρ * (A ⊗ₖ pauli l)).trace.re := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
    Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

private theorem re_trace_sum_both (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c d : Coord 2 → ℝ) :
    (ρ * ((∑ j, ((c j : ℝ) : ℂ) • pauli j) ⊗ₖ ∑ l, ((d l : ℝ) : ℂ) • pauli l)).trace.re =
      ∑ j, ∑ l, c j * d l * (ρ * (pauli j ⊗ₖ pauli l)).trace.re := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
    Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.kronecker_add, Matrix.kronecker_smul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- Conjugation by `U ⊗ V` turns the readings of every matrix by `blochRot U` on the first
qubit and `blochRot V` on the second. -/
private theorem blochPair_kronecker {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) =
      Turns.localPair (blochRot U) (blochRot V) (blochPair ρ) := by
  rw [localPair_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [blochPair, blochLeft, expect]
    rw [trace_conj_kronecker, adj_pauli hU i, Matrix.mul_one, hV, re_trace_sum_left,
      Matrix.mulVec, dotProduct]
    rfl
  · funext k
    simp only [blochPair, blochRight, expect]
    rw [trace_conj_kronecker, adj_pauli hV k, Matrix.mul_one, hU, re_trace_sum_right,
      Matrix.mulVec, dotProduct]
    rfl
  · ext i k
    simp only [blochPair, blochCorr, expect]
    rw [trace_conj_kronecker, adj_pauli hU i, adj_pauli hV k, re_trace_sum_both]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [blochCorr, expect]
    ring

/-! ## Turns about two axes, and every rotation from them -/

/-- With `c = cos(φ/2)` and `s = sin(φ/2)`, the matrix `diag(c - i s, c + i s)` turns the ball
about the pole. -/
private def zMat (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ) - s * I, 0; 0, (c : ℂ) + s * I]

/-- With `c = cos(θ/2)` and `s = sin(θ/2)`, the real matrix `[[c, -s], [s, c]]` tilts the pole
toward the first direction across it. -/
private def yMat (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

/-- The turn about the pole by the angle whose half has cosine `c` and sine `s`. -/
private def zRot (c s : ℝ) : Matrix (Coord 2) (Coord 2) ℝ :=
  aboutPole !![c ^ 2 - s ^ 2, -(2 * s * c); 2 * s * c, c ^ 2 - s ^ 2]

/-- The tilt by the angle whose half has cosine `c` and sine `s`. -/
private def yRot (c s : ℝ) : Matrix (Coord 2) (Coord 2) ℝ :=
  (!![c ^ 2 - s ^ 2, -(2 * s * c), 0; 2 * s * c, c ^ 2 - s ^ 2, 0; 0, 0, 1]).submatrix
    Turns.coordThree Turns.coordThree

private theorem zMat_unitary {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (zMat c s)ᴴ * zMat c s = 1 := by
  have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [zMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
    linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq

private theorem yMat_unitary {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (yMat c s)ᴴ * yMat c s = 1 := by
  have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [yMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
    first | ring1 | linear_combination h

private theorem blochRot_zMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    blochRot (zMat c s) = zRot c s := by
  have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  refine blochRot_eq_of fun j => ?_
  ext a b
  rcases j with ⟨⟨⟩⟩ | k
  · fin_cases a <;> fin_cases b <;>
      simp [zMat, zRot, aboutPole, pauli_pole, Qubit.σz, Matrix.mul_apply, Fin.sum_univ_two,
        Fintype.sum_sum_type, Complex.conj_ofReal] <;>
      first
        | ring1
        | linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq
        | linear_combination -h + (s : ℂ) ^ 2 * Complex.I_sq
  · fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [zMat, zRot, aboutPole, pauli_zero, pauli_one, Qubit.σx, Qubit.σy,
        Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, Complex.conj_ofReal] <;>
      first
        | ring1
        | linear_combination (s : ℂ) ^ 2 * Complex.I_sq
        | linear_combination (-(s : ℂ) ^ 2) * Complex.I_sq
        | linear_combination (2 * c * s - (s : ℂ) ^ 2 * I) * Complex.I_sq
        | linear_combination (2 * c * s + (s : ℂ) ^ 2 * I) * Complex.I_sq

private theorem blochRot_yMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    blochRot (yMat c s) = yRot c s := by
  have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  refine blochRot_eq_of fun j => ?_
  ext a b
  rcases j with ⟨⟨⟩⟩ | k
  · fin_cases a <;> fin_cases b <;>
      simp [yMat, yRot, Turns.coordThree, pauli_pole, pauli_zero, pauli_one, Qubit.σx,
        Qubit.σy, Qubit.σz, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type,
        Complex.conj_ofReal] <;>
      ring1
  · fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [yMat, yRot, Turns.coordThree, pauli_pole, pauli_zero, pauli_one, Qubit.σx,
        Qubit.σy, Qubit.σz, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type,
        Complex.conj_ofReal] <;>
      first | ring1 | linear_combination I * h | linear_combination (-I) * h

private theorem cos_half_sq (φ : ℝ) : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := by
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

private theorem cos_eq_half (φ : ℝ) :
    Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
  have h := Real.cos_two_mul (φ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at h
  linear_combination h + cos_half_sq φ

private theorem sin_eq_half (φ : ℝ) :
    Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
  have h := Real.sin_two_mul (φ / 2)
  rwa [show 2 * (φ / 2) = φ by ring] at h

/-- The unitary matrix that turns the ball about the pole by the angle `φ`. -/
private def zTurn (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  zMat (Real.cos (φ / 2)) (Real.sin (φ / 2))

/-- The unitary matrix that tilts the pole by the angle `θ`. -/
private def yTurn (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  yMat (Real.cos (θ / 2)) (Real.sin (θ / 2))

private theorem zTurn_unitary (φ : ℝ) : (zTurn φ)ᴴ * zTurn φ = 1 :=
  zMat_unitary (cos_half_sq φ)

private theorem yTurn_unitary (θ : ℝ) : (yTurn θ)ᴴ * yTurn θ = 1 :=
  yMat_unitary (cos_half_sq θ)

private theorem blochRot_zTurn (φ : ℝ) : blochRot (zTurn φ) = aboutPole (Turns.planeTurn φ) := by
  rw [zTurn, blochRot_zMat (cos_half_sq φ), zRot, Turns.planeTurn, cos_eq_half φ, sin_eq_half φ]

private theorem blochRot_yTurn (θ : ℝ) : blochRot (yTurn θ) = Turns.tilt θ := by
  rw [yTurn, blochRot_yMat (cos_half_sq θ), yRot, Turns.tilt, Turns.tiltThree, cos_eq_half θ,
    sin_eq_half θ]

private theorem unitary_mul {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hV]

/-- Every rotation of the ball is `blochRot U` for a unitary `U`: a turn about the pole, a
tilt, and a second turn about the pole (Euler angles). -/
private theorem exists_unitary_blochRot {A : Matrix (Coord 2) (Coord 2) ℝ}
    (hA : A ∈ Turns.rotationsThree) : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧
      blochRot U = A := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = A *ᵥ pole 2 := ⟨_, rfl⟩
  have hu : u ⬝ᵥ u = 1 := by
    rw [hu_def, Turns.orthogonal_dotProduct (Turns.rotation_transpose_mul hA),
      pole_dotProduct_pole]
  rw [dotProduct_self_two] at hu
  obtain ⟨r, φ, hr0, hr2, hx, hy⟩ := Turns.exists_polar (u (Sum.inr 0)) (u (Sum.inr 1))
  obtain ⟨ρ, θ, hρ0, hρ2, hc, hs⟩ := Turns.exists_polar (u (Sum.inl ())) r
  have hρ : ρ = 1 := (pow_eq_one_iff_of_nonneg hρ0 two_ne_zero).mp (by linarith)
  subst hρ
  obtain ⟨C, hC_def⟩ : ∃ C, C = aboutPole (Turns.planeTurn φ) * Turns.tilt θ := ⟨_, rfl⟩
  have hC : C ∈ Turns.rotationsThree := by
    rw [hC_def]
    exact Turns.rotationsThree_mul _ (Turns.aboutPole_mem_rotations (Turns.planeTurn_mem φ)) _
      (Turns.tilt_mem θ)
  have hCp : C *ᵥ pole 2 = u := by
    rw [hC_def]
    funext a
    rcases a with ⟨⟩ | i
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, aboutPole,
        Turns.tilt, Turns.coordThree, Turns.tiltThree, Turns.planeTurn, pole]
      linarith
    · fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.mul_apply, aboutPole, Turns.tilt, Turns.coordThree, Turns.tiltThree,
          Turns.planeTurn, pole]
        linear_combination Real.cos φ * hs + hx
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.mul_apply, aboutPole, Turns.tilt, Turns.coordThree, Turns.tiltThree,
          Turns.planeTurn, pole]
        linear_combination Real.sin φ * hs + hy
  have hD : Cᵀ * A ∈ Turns.rotationsThree :=
    Turns.rotationsThree_mul _ (Turns.transpose_mem_rotations' hC) _ hA
  have hDp : (Cᵀ * A) *ᵥ pole 2 = pole 2 := by
    rw [← Matrix.mulVec_mulVec, ← hu_def, ← hCp, Matrix.mulVec_mulVec,
      Turns.rotation_transpose_mul hC, Matrix.one_mulVec]
  obtain ⟨R, hR, hDR⟩ := Turns.eq_aboutPole_of_mulVec_pole hD hDp
  obtain ⟨ψ, rfl⟩ := Turns.eq_planeTurn hR
  have hCC : C * Cᵀ = 1 := (Turns.mem_rotations_iff'.mp hC).1
  have hA' : A = aboutPole (Turns.planeTurn φ) * Turns.tilt θ *
      aboutPole (Turns.planeTurn ψ) := by
    rw [← hC_def, ← hDR, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
  refine ⟨zTurn φ * yTurn θ * zTurn ψ,
    unitary_mul (unitary_mul (zTurn_unitary φ) (yTurn_unitary θ)) (zTurn_unitary ψ), ?_⟩
  rw [blochRot_mul _ (zTurn_unitary ψ), blochRot_mul _ (yTurn_unitary θ), blochRot_zTurn,
    blochRot_yTurn, blochRot_zTurn, hA']

/-! ## Local unitary changes are the local rotations -/

/-- **Local unitary changes turn each ball.** For unitary 2 by 2 matrices `U` and `V`, the
change `ρ ↦ (U ⊗ V) ρ (U ⊗ V)ᴴ` of two qubits acts on Pauli coordinates as `Turns.localPair A B`
for two rotations `A` and `B` of the ball (Masanes and Mueller 2011, eqs. (40) and (42), read
from the matrices to the balls). The entries of `A` are `(1/2) re tr(σ_i U σ_j Uᴴ)`, and the
same for `B` with `V`. `A` keeps lengths because the map `U ↦ A` is multiplicative and sends
`Uᴴ` to the transpose of `A`, so `Aᵀ A` is the matrix of `Uᴴ U = 1`, the identity. It has
determinant one because `U` is the square of a unitary `W`, so the determinant of `A` is a
square. The identity holds for every matrix `ρ`; it is stated for Hermitian ones, the case
used later. -/
theorem blochPair_local {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ∃ A ∈ Turns.rotationsThree, ∃ B ∈ Turns.rotationsThree,
      ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
        blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Turns.localPair A B (blochPair ρ) :=
  ⟨blochRot U, blochRot_mem hU, blochRot V, blochRot_mem hV,
    fun ρ _ => blochPair_kronecker hU hV ρ⟩

/-- **Every pair of rotations is a local unitary change.** For any two rotations `A` and `B` of
the ball there are unitary 2 by 2 matrices `U` and `V` such that conjugation by `U ⊗ V` acts on
Pauli coordinates as `Turns.localPair A B`. This is the statement that `SU(2)` covers the
rotations of three dimensions, which Masanes and Mueller 2011 take from a textbook at eq.
(40). Here it is proved with Euler angles: every rotation is a turn about the pole, a tilt and
a second turn about the pole, and each of the three comes from an explicit 2 by 2 unitary
matrix. -/
theorem exists_unitary_of_rotations {A B : Matrix (Coord 2) (Coord 2) ℝ}
    (hA : A ∈ Turns.rotationsThree) (hB : B ∈ Turns.rotationsThree) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
        blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Turns.localPair A B (blochPair ρ) := by
  obtain ⟨U, hU, rfl⟩ := exists_unitary_blochRot hA
  obtain ⟨V, hV, rfl⟩ := exists_unitary_blochRot hB
  exact ⟨U, V, hU, hV, fun ρ _ => blochPair_kronecker hU hV ρ⟩

private theorem kronecker_unitary {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- **Local rotations keep the two-qubit states.** For any two rotations `A` and `B` of the
ball, `Turns.localPair A B` carries every state of two qubits to a state of two qubits: it is
conjugation by a unitary `U ⊗ V`, which keeps a matrix positive semidefinite with trace one. -/
theorem localPair_qubitPairs : ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree,
    ∀ ω ∈ qubitPairs, Turns.localPair A B ω ∈ qubitPairs := by
  rintro A hA B hB _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
  obtain ⟨U, V, hU, hV, h⟩ := exists_unitary_of_rotations hA hB
  obtain ⟨h1, h2, -⟩ := Capacity.unitary_keeps_states _ ρ (kronecker_unitary hU hV) hρ htr
  exact ⟨_, ⟨h1, h2⟩, h ρ hρ.isHermitian⟩

/-! ## Every pure state of two qubits is a local image of a shared-bit state -/

/-- Every pair of complex numbers is a real multiple of a unit pair. -/
private theorem exists_unit_scale (a b : ℂ) : ∃ (n : ℝ) (p q : ℂ),
    conj p * p + conj q * q = 1 ∧ a = n * p ∧ b = n * q := by
  by_cases h : Complex.normSq a + Complex.normSq b = 0
  · have ha : a = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b])
    have hb : b = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b])
    exact ⟨0, 1, 0, by simp, by simp [ha], by simp [hb]⟩
  · have hpos : 0 < Complex.normSq a + Complex.normSq b :=
      lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)) (Ne.symm h)
    obtain ⟨n, hn_def⟩ : ∃ n, n = Real.sqrt (Complex.normSq a + Complex.normSq b) := ⟨_, rfl⟩
    have hn0 : n ≠ 0 := by rw [hn_def]; exact (Real.sqrt_pos.mpr hpos).ne'
    have hn2 : n ^ 2 = Complex.normSq a + Complex.normSq b := by
      rw [hn_def]; exact Real.sq_sqrt hpos.le
    have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0
    have hn2C : (n : ℂ) ^ 2 = conj a * a + conj b * b := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast hn2
    refine ⟨n, a / n, b / n, ?_, by field_simp, by field_simp⟩
    rw [map_div₀, map_div₀, Complex.conj_ofReal]
    field_simp
    linear_combination -hn2C

/-- The unitary matrix with columns `(p, q)` and `(conj q, -conj p)`. -/
private def frame (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p, conj q; q, -conj p]

/-- The unitary matrix with columns `(conj q, -conj p)` and `(p, q)`. -/
private def frame' (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![conj q, p; -conj p, q]

private theorem frame_unitary {p q : ℂ} (h : conj p * p + conj q * q = 1) :
    (frame p q)ᴴ * frame p q = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [frame, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

private theorem frame'_unitary {p q : ℂ} (h : conj p * p + conj q * q = 1) :
    (frame' p q)ᴴ * frame' p q = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [frame', Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

/-- A 2 by 2 matrix whose two rows are orthogonal has the form `N k j = l k * W j k` with `W`
unitary: each row is a multiple of a column of `W`. -/
private theorem exists_rows (N : Matrix (Fin 2) (Fin 2) ℂ)
    (h : N 0 0 * conj (N 1 0) + N 0 1 * conj (N 1 1) = 0) :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (l : Fin 2 → ℂ), Wᴴ * W = 1 ∧ ∀ k j, N k j = l k * W j k := by
  obtain ⟨n, p, q, hu, ha, hb⟩ := exists_unit_scale (N 0 0) (N 0 1)
  by_cases hn : n = 0
  · obtain ⟨m, p', q', hu', hc, hd⟩ := exists_unit_scale (N 1 0) (N 1 1)
    refine ⟨frame' p' q', ![0, m], frame'_unitary hu', fun k j => ?_⟩
    fin_cases k <;> fin_cases j <;> simp [frame', ha, hb, hc, hd, hn]
  · have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have ho' : p * conj (N 1 0) + q * conj (N 1 1) = 0 := by
      rw [ha, hb] at h
      have h' : (n : ℂ) * (p * conj (N 1 0) + q * conj (N 1 1)) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hnC
    have ho : conj p * N 1 0 + conj q * N 1 1 = 0 := by
      have h' := congrArg conj ho'
      simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h'
      linear_combination h'
    refine ⟨frame p q, ![n, q * N 1 0 - p * N 1 1], frame_unitary hu, fun k j => ?_⟩
    fin_cases k <;> fin_cases j <;> simp [frame]
    · exact ha
    · exact hb
    · linear_combination (-N 1 0) * hu + p * ho
    · linear_combination (-N 1 1) * hu + q * ho

/-- The pure state of `X ψ` is `X |ψ⟩⟨ψ| Xᴴ`. -/
private theorem ketbra_mulVec_self {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (φ : ι → ℂ) :
    Universal.ketbra (X *ᵥ φ) (X *ᵥ φ) = X * Universal.ketbra φ φ * Xᴴ := by
  rw [Universal.ketbra, Universal.ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.star_mulVec]

/-- **Schmidt form of a pure state of two qubits.** For every unit vector `ψ` of two qubits
there are unitary 2 by 2 matrices `U` and `V` and a point `(s, a, b)` of the unit sphere such
that `|ψ⟩⟨ψ| = (U ⊗ V) ρ (U ⊗ V)ᴴ`, where `ρ = ThreeDimensions.matchingState a b s` is the
qubit state of Step 4 placed on the span of `00` and `11`. So every pure state of two qubits
is a local unitary image of a pure state of the shared bit (the step of Masanes and Mueller
2011, Theorem 6, that uses the Schmidt decomposition). Proof: `U` diagonalizes `M Mᴴ`, where
`M` is `ψ` written as a 2 by 2 matrix; the rows of `Uᴴ M` are then orthogonal, and each is a
multiple of a column of one unitary `V`. The two multiples need not be real or nonnegative:
any two complex numbers `λ₀, λ₁` with `|λ₀|² + |λ₁|² = 1` give a point of the sphere. -/
theorem pure_eq_local_shared {ψ : Fin 2 × Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      ∃ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 ∧
        Universal.ketbra ψ ψ = (U ⊗ₖ V) * matchingState a b s * (U ⊗ₖ V)ᴴ := by
  obtain ⟨M, hM_def⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M = Matrix.of fun i j => ψ (i, j) :=
    ⟨_, rfl⟩
  have hH : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  obtain ⟨U, hU_def⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, rfl⟩
  have hU1 : U * star U = 1 := by rw [hU_def]; exact TwoQubitGroup.eigenvectorUnitary_mul_star hH
  have hU2 : star U * U = 1 := mul_eq_one_comm.mp hU1
  have hspec : M * Mᴴ = U * diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U := by
    rw [hU_def]; exact TwoQubitGroup.hermitian_eq_conj_diagonal hH
  obtain ⟨N, hN_def⟩ : ∃ N, N = star U * M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 2) (Fin 2) ℂ,
      D = diagonal (fun j => (hH.eigenvalues j : ℂ)) := ⟨_, rfl⟩
  rw [← hD] at hspec
  have hNN : N * Nᴴ = D := by
    have hNH : Nᴴ = Mᴴ * U := by
      rw [hN_def, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose U,
        Matrix.conjTranspose_conjTranspose]
    calc N * Nᴴ = star U * (M * Mᴴ) * U := by rw [hNH, hN_def]; simp only [Matrix.mul_assoc]
      _ = (star U * U) * D * (star U * U) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have horth : N 0 0 * conj (N 1 0) + N 0 1 * conj (N 1 1) = 0 := by
    have h := congrFun (congrFun hNN 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hD, Matrix.diagonal_apply_ne _ (by decide)] at h
    simpa [Matrix.conjTranspose_apply] using h
  obtain ⟨W, l, hW, hNl⟩ := exists_rows N horth
  have hMN : M = U * N := by rw [hN_def, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  obtain ⟨φ, hφ_def⟩ : ∃ φ : Fin 2 × Fin 2 → ℂ, φ = fun p => if p.1 = p.2 then l p.1 else 0 :=
    ⟨_, rfl⟩
  have hψφ : ψ = (U ⊗ₖ W) *ᵥ φ := by
    funext x
    obtain ⟨i, j⟩ := x
    have h := congrFun (congrFun hMN i) j
    rw [hM_def, Matrix.of_apply, Matrix.mul_apply] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hφ_def, hNl]
    ring
  have hUu : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hU2
  have hX : (U ⊗ₖ W)ᴴ * (U ⊗ₖ W) = 1 := kronecker_unitary hUu hW
  have hφ : star φ ⬝ᵥ φ = 1 := by
    rw [hψφ, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hX,
      Matrix.one_mulVec] at hψ
    exact hψ
  have hsum : conj (l 0) * l 0 + conj (l 1) * l 1 = 1 := by
    simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hφ_def] using hφ
  have hn0 : (Complex.normSq (l 0) : ℂ) = conj (l 0) * l 0 := Complex.normSq_eq_conj_mul_self
  have hn1 : (Complex.normSq (l 1) : ℂ) = conj (l 1) * l 1 := Complex.normSq_eq_conj_mul_self
  have hsumR : Complex.normSq (l 0) + Complex.normSq (l 1) = 1 := by
    have h : ((Complex.normSq (l 0) + Complex.normSq (l 1) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [hn0, hn1, hsum]
    exact_mod_cast h
  obtain ⟨z, hz⟩ : ∃ z, z = l 0 * conj (l 1) := ⟨_, rfl⟩
  have hzn : Complex.normSq z = Complex.normSq (l 0) * Complex.normSq (l 1) := by
    rw [hz, Complex.normSq_mul, Complex.normSq_conj]
  refine ⟨U, W, hUu, hW, 2 * z.re, -(2 * z.im),
    Complex.normSq (l 0) - Complex.normSq (l 1), ?_, ?_⟩
  · have h := Complex.normSq_apply z
    nlinarith [hsumR, hzn, h]
  · rw [hψφ, ketbra_mulVec_self]
    congr 2
    have hre : ((z.re : ℂ) + z.im * I) = z := Complex.re_add_im z
    have hre' : (z.re : ℂ) - z.im * I = conj z := by
      have h := Complex.re_add_im (conj z)
      rw [Complex.conj_re, Complex.conj_im] at h
      push_cast at h
      linear_combination h
    have hz' : conj z = conj (l 0) * l 1 := by rw [hz, map_mul, Complex.conj_conj]
    ext x y
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
      simp [Universal.ketbra_apply, matchingState, onMatching, hφ_def, Qubit.ρ_eq]
    · linear_combination (1 / 2 : ℂ) * hsum - (1 / 2 : ℂ) * hn0 + (1 / 2 : ℂ) * hn1
    · linear_combination -hre - hz
    · linear_combination -hre' - hz'
    · linear_combination (1 / 2 : ℂ) * hsum + (1 / 2 : ℂ) * hn0 - (1 / 2 : ℂ) * hn1

/-! ## Every two-qubit state from the shared bit, mixtures and local rotations -/

private theorem blochPair_add (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (ρ + σ) = blochPair ρ + blochPair σ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; simp [blochPair, blochLeft, expect, Matrix.add_mul, Matrix.trace_add]
  · funext i; simp [blochPair, blochRight, expect, Matrix.add_mul, Matrix.trace_add]
  · ext i k; simp [blochPair, blochCorr, expect, Matrix.add_mul, Matrix.trace_add]

private theorem blochPair_smul (c : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (c • ρ) = c • blochPair ρ := by
  rw [← Complex.coe_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [blochPair, blochLeft, expect, Matrix.trace_smul]
  · funext i
    simp [blochPair, blochRight, expect, Matrix.trace_smul]
  · ext i k
    simp [blochPair, blochCorr, expect, Matrix.trace_smul]

/-- The reading of Pauli coordinates, as a real-linear map. -/
private def blochPairL : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℝ] Pair 2 where
  toFun := blochPair
  map_add' := blochPair_add
  map_smul' := blochPair_smul

private theorem blochPair_mixture {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (X : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (∑ k, (p k : ℂ) • X k) = ∑ k, p k • blochPair (X k) := by
  simp_rw [Complex.coe_smul]
  exact map_sum blochPairL (fun k => p k • X k) Finset.univ |>.trans
    (Finset.sum_congr rfl fun k _ => map_smul blochPairL (p k) (X k))

/-- **Every two-qubit state is a state of the pair.** Let `𝒮` be a set of triples that is
convex (mixtures of states are states), contains every pure state of the shared bit of two
qubits (the triples of `matchingState a b s` with `s² + a² + b² = 1`, the sphere of
`ThreeDimensions.qubitShared`), and is carried into itself by `Turns.localPair A B` for all
rotations `A` and `B` of the ball (a reversible change of each bit, done on the pair). Then
`𝒮` contains every two-qubit state, that is, the Pauli coordinates of every density matrix.
This is the first paragraph of the proof of Masanes and Mueller 2011, Theorem 6. Proof: a
density matrix is a mixture of pure states; by the Schmidt form `pure_eq_local_shared` and
`blochPair_local` each pure state is a local rotation of a pure state of the shared bit; and
the reading `blochPair` turns mixtures of matrices into mixtures of triples. -/
theorem qubitPairs_subset_of_pure_shared {𝒮 : Set (Pair 2)} (hconv : Convex ℝ 𝒮)
    (hpure : ∀ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 → blochPair (matchingState a b s) ∈ 𝒮)
    (hloc : ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ 𝒮,
      Turns.localPair A B ω ∈ 𝒮) :
    qubitPairs ⊆ 𝒮 := by
  rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
  obtain ⟨p, ψ, hp, hsum, hψ, hρeq⟩ := Universal.mixture_of_pure_states ρ hρ htr
  have hmem : ∀ k, blochPair (Universal.ketbra (ψ k) (ψ k)) ∈ 𝒮 := by
    intro k
    obtain ⟨U, V, hU, hV, a, b, s, hs, hk⟩ := pure_eq_local_shared (hψ k)
    obtain ⟨A, hA, B, hB, h⟩ := blochPair_local hU hV
    rw [hk, h _ (matchingState_isHermitian a b s)]
    exact hloc A hA B hB _ (hpure a b s hs)
  rw [hρeq, blochPair_mixture]
  exact hconv.sum_mem (fun k _ => hp k) hsum (fun k _ => hmem k)

/-- **Every two-qubit state is a state of the pair, from the whole shared bit.** The same as
`qubitPairs_subset_of_pure_shared`, with the hypothesis that `𝒮` contains every state of the
shared bit `ThreeDimensions.qubitShared`. Only its pure states, the sphere
`s² + a² + b² = 1`, are used. -/
theorem qubitPairs_subset {𝒮 : Set (Pair 2)} (hconv : Convex ℝ 𝒮) (hshared : qubitShared ⊆ 𝒮)
    (hloc : ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ 𝒮,
      Turns.localPair A B ω ∈ 𝒮) :
    qubitPairs ⊆ 𝒮 :=
  qubitPairs_subset_of_pure_shared hconv
    (fun a b s hs => hshared ((mem_qubitShared_iff _).mpr ⟨a, b, s, hs.le, rfl⟩)) hloc

private theorem convex_states :
    Convex ℝ {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  rintro x ⟨hx, hxtr⟩ y ⟨hy, hytr⟩ a b ha hb hab
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  refine ⟨(hx.smul (Complex.zero_le_real.mpr ha)).add (hy.smul (Complex.zero_le_real.mpr hb)),
    ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hxtr, hytr, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

/-- The two-qubit states form a convex set of triples. -/
private theorem convex_qubitPairs : Convex ℝ qubitPairs :=
  convex_states.linear_image blochPairL

/-- **The hypotheses of `qubitPairs_subset` can hold together.** The set of all two-qubit
states `TwoBits.qubitPairs` is convex, contains the shared bit `ThreeDimensions.qubitShared`,
and is carried into itself by every pair of rotations of the two balls. -/
theorem qubitPairs_meets_lower_hypotheses :
    Convex ℝ qubitPairs ∧ qubitShared ⊆ qubitPairs ∧
      ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ qubitPairs,
        Turns.localPair A B ω ∈ qubitPairs :=
  ⟨convex_qubitPairs, qubitShared_subset, localPair_qubitPairs⟩

/-- **The hypotheses of `qubitPairs_subset_of_pure_shared` can hold together.** The set of all
two-qubit states `TwoBits.qubitPairs` is convex, contains every pure state of the shared bit,
and is carried into itself by every pair of rotations of the two balls. -/
theorem qubitPairs_meets_pure_shared_hypotheses :
    Convex ℝ qubitPairs ∧
      (∀ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 → blochPair (matchingState a b s) ∈ qubitPairs) ∧
      ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ qubitPairs,
        Turns.localPair A B ω ∈ qubitPairs :=
  ⟨convex_qubitPairs,
    fun a b s hs => qubitShared_subset ((mem_qubitShared_iff _).mpr ⟨a, b, s, hs.le, rfl⟩),
    localPair_qubitPairs⟩

/-! ## Pure states -/

/-- **The extreme two-qubit states are pure.** Every extreme point of the set of two-qubit
states is the reading of `|ψ⟩⟨ψ|` for a unit vector `ψ`. A density matrix is a mixture of the
pure states of its eigenvectors, so its reading lies in the convex hull of their readings; an
extreme point of the whole set that lies in that hull is one of them. The hypothesis can hold:
`blochPair_ketbra_mem_extremePoints` gives an extreme point. -/
theorem extremePoints_qubitPairs {ω : Pair 2} (hω : ω ∈ qubitPairs.extremePoints ℝ) :
    ∃ ψ : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ω = blochPair (Universal.ketbra ψ ψ) := by
  obtain ⟨ρ, ⟨hρ, htr⟩, rfl⟩ := hω.1
  obtain ⟨p, ψ, hp, hsum, hψ, hρeq⟩ := Universal.mixture_of_pure_states ρ hρ htr
  obtain ⟨T, hT_def⟩ : ∃ T : Set (Pair 2),
      T = Set.range fun k => blochPair (Universal.ketbra (ψ k) (ψ k)) := ⟨_, rfl⟩
  have hT : T ⊆ qubitPairs := by
    rw [hT_def]
    rintro _ ⟨k, rfl⟩
    refine ⟨Universal.ketbra (ψ k) (ψ k), ⟨Universal.ketbra_posSemidef (ψ k), ?_⟩, rfl⟩
    rw [Universal.ketbra_trace, hψ k]
  have hin : blochPair ρ ∈ convexHull ℝ T := by
    rw [hρeq, blochPair_mixture]
    exact (convex_convexHull ℝ T).sum_mem (fun k _ => hp k) hsum
      (fun k _ => subset_convexHull ℝ T (by rw [hT_def]; exact ⟨k, rfl⟩))
  have hext : blochPair ρ ∈ (convexHull ℝ T).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_min hT convex_qubitPairs) ⟨hin, hω⟩
  have hk := extremePoints_convexHull_subset hext
  rw [hT_def] at hk
  obtain ⟨k, hk⟩ := hk
  exact ⟨ψ k, hψ k, hk.symm⟩

/-- The state "both qubits read 0". -/
private def e00 : Fin 2 × Fin 2 → ℂ := Pi.single ((0 : Fin 2), (0 : Fin 2)) 1

/-- The sum of the three pole readings: first bit, second bit, and their correlation. For a
density matrix it is four times its `00` corner, less one. -/
private def poleSum (ω : Pair 2) : ℝ :=
  ω.1 (Sum.inl ()) + ω.2.1 (Sum.inl ()) + ω.2.2 (Sum.inl ()) (Sum.inl ())

private theorem poleSum_blochPair (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    poleSum (blochPair ρ) + ρ.trace.re = 4 * (ρ (0, 0) (0, 0)).re := by
  simp [poleSum, blochPair, blochLeft, blochRight, blochCorr, expect, pauli, Qubit.σz,
    Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem diag_re (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (ρ (0, 0) (0, 0)).re + (ρ (0, 1) (0, 1)).re + (ρ (1, 0) (1, 0)).re +
      (ρ (1, 1) (1, 1)).re = 1 ∧ ∀ j, 0 ≤ (ρ j j).re ∧ (ρ j j).im = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · have := congrArg Complex.re htr
    simpa [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using this
  · have h := Complex.nonneg_iff.mp (hρ.diag_nonneg (i := j))
    exact ⟨h.1, h.2.symm⟩

private theorem corner_re_le {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : (ρ (0, 0) (0, 0)).re ≤ 1 := by
  obtain ⟨h, hj⟩ := diag_re ρ hρ htr
  linarith [(hj (0, 1)).1, (hj (1, 0)).1, (hj (1, 1)).1]

/-- A density matrix of two qubits whose `00` corner is `1` is `|00⟩⟨00|`: the other diagonal
entries vanish, and a positive semidefinite matrix with a zero diagonal entry has a zero row and
column there. -/
private theorem eq_ketbra_of_corner {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (h1 : 1 ≤ (ρ (0, 0) (0, 0)).re) :
    ρ = Universal.ketbra e00 e00 := by
  obtain ⟨h, hj⟩ := diag_re ρ hρ htr
  have hd : ∀ j, j ≠ ((0 : Fin 2), (0 : Fin 2)) → ρ j j = 0 := by
    have hle : ∀ j, j ≠ ((0 : Fin 2), (0 : Fin 2)) → (ρ j j).re ≤ 0 := by
      intro j hj0
      obtain ⟨a, b⟩ := j
      fin_cases a <;> fin_cases b <;> simp at hj0 ⊢ <;>
        linarith [(hj (0, 1)).1, (hj (1, 0)).1, (hj (1, 1)).1]
    intro j hj0
    exact Complex.ext (le_antisymm (hle j hj0) (hj j).1) (hj j).2
  have hcol : ∀ j, j ≠ ((0 : Fin 2), (0 : Fin 2)) → ∀ i, ρ i j = 0 := by
    intro j hj0 i
    have hz : star (Pi.single j (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single j 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hd j hj0]
    have := congrFun (hρ.dotProduct_mulVec_zero_iff.mp hz) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hrow : ∀ j, j ≠ ((0 : Fin 2), (0 : Fin 2)) → ∀ i, ρ j i = 0 := by
    intro j hj0 i
    rw [← hρ.1.apply, hcol j hj0 i, star_zero]
  have h00 : ρ (0, 0) (0, 0) = 1 := by
    apply Complex.ext
    · simp only [Complex.one_re]; linarith [corner_re_le hρ htr]
    · simpa using (hj (0, 0)).2
  ext a b
  rw [Universal.ketbra_apply]
  by_cases ha : a = ((0 : Fin 2), (0 : Fin 2))
  · by_cases hb : b = ((0 : Fin 2), (0 : Fin 2))
    · subst ha hb; simp [e00, h00]
    · rw [hcol b hb a]; simp [e00, Pi.single_apply, hb]
  · rw [hrow a ha b]; simp [e00, Pi.single_apply, ha]

/-- **The state "both qubits read 0" is extreme.** The reading of `|00⟩⟨00|` is an extreme point
of the set of two-qubit states, so the hypothesis of `extremePoints_qubitPairs` can hold. Proof:
the sum of the three pole readings, first bit plus second bit plus their correlation, is
`4 ρ₀₀,₀₀ - 1` for a density matrix `ρ`. It is at most `3`, and it equals `3` only for
`ρ = |00⟩⟨00|`, since a positive semidefinite matrix with a zero diagonal entry has a zero row
and column there. A mixture of two states with this value 3 must take it at both. -/
theorem blochPair_ketbra_mem_extremePoints :
    blochPair (Universal.ketbra (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1)
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1)) ∈ qubitPairs.extremePoints ℝ := by
  change blochPair (Universal.ketbra e00 e00) ∈ qubitPairs.extremePoints ℝ
  have hstate : (Universal.ketbra e00 e00).PosSemidef ∧ (Universal.ketbra e00 e00).trace = 1 :=
    ⟨Universal.ketbra_posSemidef _, by rw [Universal.ketbra_trace]; simp [e00]⟩
  have hval : poleSum (blochPair (Universal.ketbra e00 e00)) = 3 := by
    have := poleSum_blochPair (Universal.ketbra e00 e00)
    rw [hstate.2] at this
    simp [Universal.ketbra_apply, e00] at this
    simp only [e00]
    linarith
  have hle : ∀ ω ∈ qubitPairs, poleSum ω ≤ 3 := by
    rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
    have := poleSum_blochPair ρ
    rw [htr] at this
    simp only [Complex.one_re] at this
    linarith [corner_re_le hρ htr]
  have heq : ∀ ω ∈ qubitPairs, 3 ≤ poleSum ω → ω = blochPair (Universal.ketbra e00 e00) := by
    rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩ h3
    have := poleSum_blochPair ρ
    rw [htr] at this
    simp only [Complex.one_re] at this
    rw [eq_ketbra_of_corner hρ htr (by linarith)]
  refine mem_extremePoints.mpr ⟨⟨_, hstate, rfl⟩, fun x₁ hx₁ x₂ hx₂ hx => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hx
  have hsum := congrArg poleSum hx
  simp only [poleSum, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsum
  have h1 := hle x₁ hx₁
  have h2 := hle x₂ hx₂
  simp only [poleSum] at h1 h2 hval
  refine ⟨heq x₁ hx₁ ?_, heq x₂ hx₂ ?_⟩ <;> simp only [poleSum] <;> nlinarith

/-- **Every pure state is reached from `00`.** For every unit vector `ψ` of two qubits there is
a unitary 4 by 4 matrix `U` with `U e₀₀ = ψ`, where `e₀₀` is the state "both qubits read 0".
This is `Universal.continuous_reversible_path` at time one. -/
theorem exists_unitary_mulVec {ψ : Fin 2 × Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 = ψ := by
  have he : star (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ)) ⬝ᵥ
      Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) = 1 := by
    simp [dotProduct_single]
  obtain ⟨U, -, -, -, hUt, hU1⟩ := Universal.continuous_reversible_path _ ψ he hψ
  exact ⟨U 1, Matrix.mem_unitaryGroup_iff'.mp (hUt 1), hU1⟩

end

end Theory.PairLocal
