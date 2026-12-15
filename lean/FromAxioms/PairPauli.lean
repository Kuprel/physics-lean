import FromAxioms.TwoBits
import FromAxioms.Universal

/-!
# Pauli coordinates of a pair of qubits

`ThreeDimensions.blochPair` reads a triple `(x, y, T)` from a 4 by 4 complex matrix: the
Pauli averages of each qubit and the table of their correlations. This file shows that the
reading loses nothing for Hermitian matrices, and that every triple is read from one. It is
the first step of the pair part of the reconstruction of Masanes and Mueller (New J. Phys. 13
(2011) 063001, arXiv:1004.1483, Sections IV H and IV I, eqs. (41) and (43)), done here by direct
computation with the sixteen products of the identity and the Pauli matrices.

* `exists_blochPair_eq`: every triple is the reading of a Hermitian matrix of trace one,
  namely `(1/4)(1 ⊗ 1 + Σ x_i σ_i ⊗ 1 + Σ y_j 1 ⊗ σ_j + Σ T_ij σ_i ⊗ σ_j)`.
* `eq_of_blochPair_eq`: two Hermitian matrices with the same trace and the same reading are
  equal.
* `exists_unique_trace_rule`: so each triple has exactly one such matrix, and the odds of
  the triple for a rule on each qubit are given by the trace rule with that matrix.
* `blochPair_product`: for any vectors `x` and `y`, the Kronecker product of the one-qubit
  matrices `(1 + x ⬝ σ)/2` and `(1 + y ⬝ σ)/2` reads as `(x, y, x yᵀ)`.
* `trace_mul_re`: for a Hermitian `ρ` of trace one and any `σ` of trace one, the real part
  of `tr(ρ σ)` is `(1 + dot)/4`, where `dot` is the sum of the products of the matching
  coordinates.
* `mem_qubitPairs_iff`: a Hermitian matrix of trace one reads into `TwoBits.qubitPairs`
  exactly when it is positive semidefinite.
* `blochPair_conj`: conjugation by a unitary matrix acts on readings by a real-linear map
  that keeps the sum of the squares of the fifteen coordinates.

The proofs use `Universal.exists_complex_coefficients` (the sixteen products span all 4 by 4
matrices) and the fact that `tr(P_i P_j)` is `4` when `i = j` and `0` otherwise. Together
they write every matrix as the sum of the sixteen products weighted by a quarter of its traces
against them. Masanes and Mueller state eq. (43) as a direct calculation; here it comes from
that one expansion, which also gives uniqueness and the action of unitary conjugation.
Nothing here is assumed or cited.
-/

namespace FromAxioms.PairPauli

open Matrix ThreeDimensions TwoBits
open scoped Kronecker ComplexOrder

noncomputable section

/-! ## Two ways to number the Pauli matrices -/

/-- `Universal.pauli` numbers the Pauli matrices `x, y, z` as `0, 1, 2`. The coordinates
`Coord 2` of `ThreeDimensions` put the pole `z` first. -/
private def pauliIndex : Fin 3 → Coord 2 := ![Sum.inr 0, Sum.inr 1, Sum.inl ()]

@[simp] private theorem pauliIndex_zero : pauliIndex 0 = Sum.inr 0 := rfl

@[simp] private theorem pauliIndex_one : pauliIndex 1 = Sum.inr 1 := rfl

@[simp] private theorem pauliIndex_two : pauliIndex 2 = Sum.inl () := rfl

private theorem pauliIndex_surjective (i : Coord 2) : ∃ a, pauliIndex a = i := by
  rcases i with ⟨⟩ | k
  · exact ⟨2, rfl⟩
  · fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem pauli_pauliIndex (a : Fin 3) : pauli (pauliIndex a) = Universal.pauli a := by
  fin_cases a
  · simp [pauliIndex, Universal.pauli, pauli_zero]
  · simp [pauliIndex, Universal.pauli, pauli_one]
  · simp [pauliIndex, Universal.pauli, pauli_pole]

/-! ## The fifteen coordinates in the order of `Universal.P` -/

/-- The coordinates of a triple, placed on the sixteen products `Universal.P`. The place of
the identity product gets `0`. -/
private def pauliCoef (ω : Pair 2) (j : Fin 4 × Fin 4) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) 0 (fun b => ω.2.1 (pauliIndex b)) j.2)
    (fun a => Fin.cases (motive := fun _ => ℝ) (ω.1 (pauliIndex a))
      (fun b => ω.2.2 (pauliIndex a) (pauliIndex b)) j.2)
    j.1

@[simp] private theorem pauliCoef_zero_zero (ω : Pair 2) : pauliCoef ω (0, 0) = 0 := rfl

@[simp] private theorem pauliCoef_succ_zero (ω : Pair 2) (a : Fin 3) :
    pauliCoef ω (a.succ, 0) = ω.1 (pauliIndex a) := rfl

@[simp] private theorem pauliCoef_zero_succ (ω : Pair 2) (b : Fin 3) :
    pauliCoef ω (0, b.succ) = ω.2.1 (pauliIndex b) := rfl

@[simp] private theorem pauliCoef_succ_succ (ω : Pair 2) (a b : Fin 3) :
    pauliCoef ω (a.succ, b.succ) = ω.2.2 (pauliIndex a) (pauliIndex b) := rfl

private theorem pauliCoef_injective {ω ω' : Pair 2} (h : ∀ j, pauliCoef ω j = pauliCoef ω' j) :
    ω = ω' := by
  obtain ⟨x, y, T⟩ := ω
  obtain ⟨x', y', T'⟩ := ω'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    obtain ⟨a, rfl⟩ := pauliIndex_surjective i
    exact h (a.succ, 0)
  · funext i
    obtain ⟨b, rfl⟩ := pauliIndex_surjective i
    exact h (0, b.succ)
  · ext i k
    obtain ⟨a, rfl⟩ := pauliIndex_surjective i
    obtain ⟨b, rfl⟩ := pauliIndex_surjective k
    exact h (a.succ, b.succ)

private theorem pauliCoef_add (ω ω' : Pair 2) (j : Fin 4 × Fin 4) :
    pauliCoef (ω + ω') j = pauliCoef ω j + pauliCoef ω' j := by
  obtain ⟨a, b⟩ := j
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;> simp

private theorem pauliCoef_smul (c : ℝ) (ω : Pair 2) (j : Fin 4 × Fin 4) :
    pauliCoef (c • ω) j = c * pauliCoef ω j := by
  obtain ⟨a, b⟩ := j
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩ <;> simp

private theorem sum_pauliCoef_mul (ω ω' : Pair 2) :
    ∑ j, pauliCoef ω j * pauliCoef ω' j =
      ω.1 ⬝ᵥ ω'.1 + ω.2.1 ⬝ᵥ ω'.2.1 + ∑ i, ∑ k, ω.2.2 i k * ω'.2.2 i k := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ (n := 3), Fin.sum_univ_three, pauliCoef_zero_zero,
    pauliCoef_succ_zero, pauliCoef_zero_succ, pauliCoef_succ_succ, pauliIndex_zero,
    pauliIndex_one, pauliIndex_two, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Fin.sum_univ_two]
  ring

/-! ## Readings as traces against the sixteen products -/

private theorem P_zero_zero : Universal.P (0, 0) = 1 := by
  simp [Universal.P, Universal.pauli4_zero]

private theorem pauliCoef_blochPair (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (j : Fin 4 × Fin 4) :
    pauliCoef (blochPair ρ) j = if j = (0, 0) then 0 else (ρ * Universal.P j).trace.re := by
  obtain ⟨a, b⟩ := j
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · simp
  · simp [Fin.succ_ne_zero, blochPair, blochRight, expect, Universal.P, Universal.pauli4_zero,
      Universal.pauli4_succ, pauli_pauliIndex]
  · simp [Fin.succ_ne_zero, blochPair, blochLeft, expect, Universal.P, Universal.pauli4_zero,
      Universal.pauli4_succ, pauli_pauliIndex]
  · simp [Fin.succ_ne_zero, blochPair, blochCorr, expect, Universal.P, Universal.pauli4_succ,
      pauli_pauliIndex]

private theorem pauli4_mul_trace (a b : Fin 4) :
    (Universal.pauli4 a * Universal.pauli4 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Universal.pauli4, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two] <;> norm_num

private theorem P_mul_trace (i j : Fin 4 × Fin 4) :
    (Universal.P i * Universal.P j).trace = if i = j then 4 else 0 := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  rw [Universal.P, Universal.P, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    pauli4_mul_trace, pauli4_mul_trace]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]
  norm_num

/-- Every 4 by 4 matrix is the sum of the sixteen products, each weighted by a quarter of
its trace against the matrix. -/
private theorem expansion (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    X = ∑ j, ((X * Universal.P j).trace / 4) • Universal.P j := by
  obtain ⟨c, hc⟩ := Universal.exists_complex_coefficients X
  have h : ∀ j, (X * Universal.P j).trace = 4 * c j := by
    intro j
    rw [hc, Finset.sum_mul, Matrix.trace_sum]
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, P_mul_trace, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  calc X = ∑ j, c j • Universal.P j := hc
    _ = ∑ j, ((X * Universal.P j).trace / 4) • Universal.P j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h j]
        congr 1
        ring

private theorem trace_real {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hX : X.IsHermitian)
    (j : Fin 4 × Fin 4) :
    (((X * Universal.P j).trace.re : ℝ) : ℂ) = (X * Universal.P j).trace := by
  have h : star (X * Universal.P j).trace = (X * Universal.P j).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Universal.P_conjTranspose,
      hX.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp h

/-! ## The traceless part of a triple -/

/-- The traceless Hermitian matrix of a triple: `(1/4)` times the sum of its fifteen
coordinates times the matching products. -/
private def lin (ω : Pair 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ j, ((pauliCoef ω j : ℂ) / 4) • Universal.P j

/-- The matrix of a triple: a quarter of the identity plus the traceless part. -/
def pairMatrix (ω : Pair 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • 1 + lin ω

private theorem lin_add (ω ω' : Pair 2) : lin (ω + ω') = lin ω + lin ω' := by
  simp only [lin, pauliCoef_add, ← Finset.sum_add_distrib, Complex.ofReal_add, add_div, add_smul]

private theorem lin_smul (c : ℝ) (ω : Pair 2) : lin (c • ω) = (c : ℂ) • lin ω := by
  simp only [lin, pauliCoef_smul, Finset.smul_sum, smul_smul, Complex.ofReal_mul, mul_div_assoc]

private theorem lin_isHermitian (ω : Pair 2) : (lin ω).IsHermitian := by
  simp only [Matrix.IsHermitian, lin, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Universal.P_conjTranspose]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [Complex.conj_ofReal]

private theorem lin_mul_trace (ω : Pair 2) (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (lin ω * Y).trace = ∑ j, ((pauliCoef ω j : ℂ) / 4) * (Universal.P j * Y).trace := by
  simp only [lin, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

private theorem lin_mul_P_trace (ω : Pair 2) (k : Fin 4 × Fin 4) :
    (lin ω * Universal.P k).trace = pauliCoef ω k := by
  rw [lin_mul_trace]
  simp_rw [P_mul_trace, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

private theorem trace_lin (ω : Pair 2) : (lin ω).trace = 0 := by
  have h := lin_mul_P_trace ω (0, 0)
  rw [P_zero_zero, Matrix.mul_one, pauliCoef_zero_zero, Complex.ofReal_zero] at h
  exact h

private theorem lin_mul_lin_trace (ω ω' : Pair 2) :
    (lin ω * lin ω').trace =
      ((ω.1 ⬝ᵥ ω'.1 + ω.2.1 ⬝ᵥ ω'.2.1 + ∑ i, ∑ k, ω.2.2 i k * ω'.2.2 i k : ℝ) : ℂ) /
        4 := by
  rw [lin_mul_trace, ← sum_pauliCoef_mul]
  simp_rw [Matrix.trace_mul_comm (Universal.P _), lin_mul_P_trace]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The real part of `tr(lin ω * Y)` for any matrix `Y`, from the coordinates of `ω` and the
reading of `Y`. -/
private theorem lin_mul_trace_re (ω : Pair 2) (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (lin ω * Y).trace.re = (∑ j, pauliCoef ω j * pauliCoef (blochPair Y) j) / 4 := by
  rw [lin_mul_trace, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pauliCoef_blochPair, Matrix.trace_mul_comm (Universal.P j)]
  split_ifs with hj
  · rw [hj, pauliCoef_zero_zero]
    simp
  · simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-- The reading of a matrix is additive. -/
private theorem blochPair_add (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (ρ + σ) = blochPair ρ + blochPair σ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; simp [blochPair, blochLeft, expect, Matrix.add_mul, Matrix.trace_add]
  · funext i; simp [blochPair, blochRight, expect, Matrix.add_mul, Matrix.trace_add]
  · ext i k; simp [blochPair, blochCorr, expect, Matrix.add_mul, Matrix.trace_add]

private theorem blochPair_lin (ω : Pair 2) : blochPair (lin ω) = ω := by
  refine pauliCoef_injective fun j => ?_
  rw [pauliCoef_blochPair]
  split_ifs with hj
  · rw [hj, pauliCoef_zero_zero]
  · rw [lin_mul_P_trace, Complex.ofReal_re]

private theorem blochPair_smul_one (c : ℂ) :
    blochPair (c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 0 := by
  refine pauliCoef_injective fun j => ?_
  have h0 : pauliCoef (0 : Pair 2) j = 0 := by simpa using pauliCoef_smul 0 0 j
  rw [pauliCoef_blochPair, h0]
  split_ifs with hj
  · rfl
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Universal.P_trace, if_neg hj,
      smul_zero, Complex.zero_re]

theorem blochPair_pairMatrix (ω : Pair 2) : blochPair (pairMatrix ω) = ω := by
  rw [pairMatrix, blochPair_add, blochPair_smul_one, blochPair_lin, zero_add]

theorem pairMatrix_isHermitian (ω : Pair 2) : (pairMatrix ω).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ (lin_isHermitian ω)
  simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]

theorem trace_pairMatrix (ω : Pair 2) : (pairMatrix ω).trace = 1 := by
  rw [pairMatrix, Matrix.trace_add, trace_lin, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- A Hermitian matrix is a quarter of its trace times the identity plus the traceless part
of its reading. -/
private theorem expand_hermitian {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hX : X.IsHermitian) : X = (X.trace / 4) • 1 + lin (blochPair X) := by
  calc X = ∑ j, ((X * Universal.P j).trace / 4) • Universal.P j := expansion X
    _ = ∑ j, ((if j = (0, 0) then X.trace / 4 else 0) • Universal.P j +
          ((pauliCoef (blochPair X) j : ℂ) / 4) • Universal.P j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul]
        congr 1
        rw [pauliCoef_blochPair]
        split_ifs with hj
        · rw [hj, P_zero_zero, Matrix.mul_one, Complex.ofReal_zero, zero_div, add_zero]
        · rw [trace_real hX, zero_add]
    _ = (X.trace / 4) • 1 + lin (blochPair X) := by
        rw [Finset.sum_add_distrib, lin]
        simp_rw [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true, P_zero_zero]

/-- The trace of a product of two Hermitian matrices, from their traces and readings. -/
private theorem trace_mul_eq {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace = (X.trace * Y.trace +
      (((blochPair X).1 ⬝ᵥ (blochPair Y).1 + (blochPair X).2.1 ⬝ᵥ (blochPair Y).2.1 +
        ∑ i, ∑ j, (blochPair X).2.2 i j * (blochPair Y).2.2 i j : ℝ) : ℂ)) / 4 := by
  conv_lhs => rw [expand_hermitian hX, expand_hermitian hY]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, lin_mul_lin_trace]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_one, trace_lin, smul_eq_mul]
  simp
  ring

/-- Reconstruct a trace-one Hermitian matrix from its fifteen real coordinates. -/
def pairAffine : Pair 2 →ᵃ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun := pairMatrix
  linear :=
    { toFun := lin
      map_add' := lin_add
      map_smul' := fun c v => (lin_smul c v).trans (Complex.coe_smul c _) }
  map_vadd' := by
    intro p v
    change pairMatrix (v + p) = lin v + pairMatrix p
    rw [pairMatrix, pairMatrix, lin_add]
    abel

/-! ## The exported results -/

/-- **Every triple is read from a matrix.** For every triple `ω = (x, y, T)` there is a
Hermitian 4 by 4 matrix of trace one whose Pauli averages and correlations are `ω`. It is
`(1/4)(1 ⊗ 1 + Σ x_i σ_i ⊗ 1 + Σ y_j 1 ⊗ σ_j + Σ T_ij σ_i ⊗ σ_j)`. -/
theorem exists_blochPair_eq (ω : Pair 2) :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω :=
  ⟨pairMatrix ω, pairMatrix_isHermitian ω, trace_pairMatrix ω, blochPair_pairMatrix ω⟩

/-- **The reading loses nothing.** Two Hermitian 4 by 4 matrices with the same trace and the
same Pauli averages and correlations are equal. -/
theorem eq_of_blochPair_eq {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (htr : ρ.trace = σ.trace)
    (h : blochPair ρ = blochPair σ) : ρ = σ := by
  rw [expand_hermitian hρ, expand_hermitian hσ, htr, h]

/-- **One matrix for each triple, with the trace rule.** For every triple `ω` there is
exactly one Hermitian 4 by 4 matrix of trace one whose reading is `ω`. For that matrix, the
odds that the rule `e` on the first qubit and the rule `f` on the second both say yes are the
real part of `tr(ρ (E ⊗ F))`, where `E` and `F` are the matrices of the rules (Masanes and
Mueller 2011, eqs. (27) and (41)). -/
theorem exists_unique_trace_rule (ω : Pair 2) :
    ∃! ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω ∧
        ∀ e f : Rule 2, odds ω e f = (ρ * (ruleMatrix e ⊗ₖ ruleMatrix f)).trace.re := by
  refine ⟨pairMatrix ω, ⟨pairMatrix_isHermitian ω, trace_pairMatrix ω,
    blochPair_pairMatrix ω, fun e f => ?_⟩, ?_⟩
  · have h := odds_blochPair (pairMatrix ω) (trace_pairMatrix ω) e f
    rwa [blochPair_pairMatrix] at h
  · rintro σ ⟨hσ, hσtr, hσω, -⟩
    exact eq_of_blochPair_eq hσ (pairMatrix_isHermitian ω)
      (by rw [hσtr, trace_pairMatrix]) (by rw [hσω, blochPair_pairMatrix])

private theorem trace_ruleMatrix_yes (x : Coord 2 → ℝ) : (ruleMatrix (yes x)).trace = 1 := by
  simp [ruleMatrix, yes, Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one,
    pauli_pole, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two]

private theorem trace_ruleMatrix_yes_mul (x : Coord 2 → ℝ) (i : Coord 2) :
    (ruleMatrix (yes x) * pauli i).trace = (x i : ℂ) := by
  rcases i with ⟨⟨⟩⟩ | k
  · simp [ruleMatrix, yes, Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one,
      pauli_pole, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two, Matrix.add_mul]
    ring
  · fin_cases k
    · simp [ruleMatrix, yes, Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one,
        pauli_pole, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two, Matrix.add_mul]
      ring
    · simp [ruleMatrix, yes, Fintype.sum_sum_type, Fin.sum_univ_two, pauli_zero, pauli_one,
        pauli_pole, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two, Matrix.add_mul]
      linear_combination (-(x (Sum.inr 1) : ℂ)) * Complex.I_sq

/-- **Products read as products.** For any vectors `x` and `y`, the Kronecker product of the
one-qubit matrices `(1 + x ⬝ σ)/2` and `(1 + y ⬝ σ)/2` reads as the two vectors `x` and `y`
with the correlation table `x yᵀ`. When both vectors lie in the unit ball this is a product
state, the case of Masanes and Mueller 2011, eq. (25); the identity itself needs no bound on
the lengths. -/
theorem blochPair_product (x y : Coord 2 → ℝ) :
    blochPair (ruleMatrix (yes x) ⊗ₖ ruleMatrix (yes y)) = (x, y, Matrix.vecMulVec x y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [blochPair, blochLeft, expect, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_ruleMatrix_yes_mul, trace_ruleMatrix_yes]
  · funext i
    simp [blochPair, blochRight, expect, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_ruleMatrix_yes_mul, trace_ruleMatrix_yes]
  · ext i k
    simp [blochPair, blochCorr, expect, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_ruleMatrix_yes_mul, Matrix.vecMulVec_apply]

/-- **The overlap of two matrices from their readings.** Let `ρ` be a Hermitian 4 by 4
matrix of trace one and `σ` any 4 by 4 matrix of trace one. Then the real part of `tr(ρ σ)` is
`(1 + dot)/4`, where `dot` adds the products of the matching coordinates of the two readings
(Masanes and Mueller 2011, eq. (43), where both are states). Only `ρ` needs to be Hermitian:
its sixteen coefficients are then real, so the real part of `tr(ρ σ)` only sees the readings
of `σ`. -/
theorem trace_mul_re {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    (ρ * σ).trace.re = (1 + ((blochPair ρ).1 ⬝ᵥ (blochPair σ).1 +
      (blochPair ρ).2.1 ⬝ᵥ (blochPair σ).2.1 +
        ∑ i, ∑ j, (blochPair ρ).2.2 i j * (blochPair σ).2.2 i j)) / 4 := by
  conv_lhs => rw [expand_hermitian hρ]
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, lin_mul_trace_re, sum_pauliCoef_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hρtr, hσtr, smul_eq_mul]
  norm_num
  ring

/-- **The two-qubit states in Pauli coordinates.** A Hermitian 4 by 4 matrix of trace one
reads into the set of two-qubit states exactly when it is positive semidefinite. -/
theorem mem_qubitPairs_iff {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    blochPair ρ ∈ qubitPairs ↔ ρ.PosSemidef := by
  constructor
  · rintro ⟨σ, ⟨hσ, hσtr⟩, h⟩
    rwa [← eq_of_blochPair_eq hσ.isHermitian hρ (by rw [hσtr, htr]) h]
  · intro h
    exact ⟨ρ, ⟨h, htr⟩, rfl⟩

/-- **Unitary conjugation in Pauli coordinates.** Conjugation by a unitary 4 by 4 matrix `U`
acts on the readings of Hermitian matrices by a real-linear map of triples, and that map keeps
the sum of the squares of the fifteen coordinates. -/
theorem blochPair_conj {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    ∃ g : Pair 2 →ₗ[ℝ] Pair 2,
      (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
        blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
      ∀ ω : Pair 2, (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 +
          ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  let g : Pair 2 →ₗ[ℝ] Pair 2 :=
    { toFun := fun ω => blochPair (U * lin ω * Uᴴ)
      map_add' := fun ω ω' => by
        simp only [lin_add, Matrix.mul_add, Matrix.add_mul, blochPair_add]
      map_smul' := fun c ω => by
        simp only [lin_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        refine pauliCoef_injective fun j => ?_
        rw [pauliCoef_smul, pauliCoef_blochPair, pauliCoef_blochPair]
        split_ifs
        · simp
        · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] }
  refine ⟨g, fun ρ hρ => ?_, fun ω => ?_⟩
  · change blochPair (U * ρ * Uᴴ) = blochPair (U * lin (blochPair ρ) * Uᴴ)
    conv_lhs => rw [expand_hermitian hρ]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU',
      blochPair_add, blochPair_smul_one, zero_add]
  · have hA := lin_isHermitian ω
    have hX : (U * lin ω * Uᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose U hA
    have htrX : (U * lin ω * Uᴴ).trace = 0 := by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, trace_lin]
    have h1 := trace_mul_eq hX hX
    have h2 := trace_mul_eq hA hA
    rw [htrX] at h1
    rw [trace_lin, blochPair_lin] at h2
    have h3 : (U * lin ω * Uᴴ * (U * lin ω * Uᴴ)).trace = (lin ω * lin ω).trace := by
      rw [show U * lin ω * Uᴴ * (U * lin ω * Uᴴ) = U * (lin ω * (Uᴴ * U) * lin ω) * Uᴴ by
          simp only [Matrix.mul_assoc], hU, Matrix.mul_one, Matrix.trace_mul_cycle, hU,
        Matrix.one_mul]
    rw [h3, h2] at h1
    have h4 := congrArg Complex.re h1
    simp only [mul_zero, zero_add, Complex.div_ofNat_re, Complex.ofReal_re] at h4
    obtain ⟨b, hb⟩ : ∃ b, b = blochPair (U * lin ω * Uᴴ) := ⟨_, rfl⟩
    rw [← hb] at h4
    have h5 : b.1 ⬝ᵥ b.1 + b.2.1 ⬝ᵥ b.2.1 + ∑ i, ∑ j, b.2.2 i j * b.2.2 i j =
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j := by
      linarith
    subst hb
    exact h5

end

end FromAxioms.PairPauli
