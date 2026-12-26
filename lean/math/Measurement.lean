import math.Composite
import math.Capacity
import math.Qubit

/-!
# Projective measurement with an orthogonal record

The recording isometry sends ψ to the vector with components Kᵢ ψ in the
orthogonal record slots. For a projective measurement we make the additional
choice Kᵢ = Pᵢ. This implements the Lüders update without further disturbance
inside the selected subspace. The last example shows why the probabilities
alone cannot impose this choice. Conditioning on an observed outcome leaves
open why a single outcome is observed.

Everything here is stated inside quantum theory with any finite number `N` of levels: states
are density matrices, operations are given by operators `Kᵢ` with `∑ Kᵢ† Kᵢ = 1`, and the odds
of an outcome follow the trace rule `tr(ρ E)`. The finite reconstruction in `QuantumTheory` supplies the
states, reversible changes and odds under its explicit operational inputs. The particular
operators describing the state after a measurement are extra data here.
-/

namespace Theory.Measurement

open Matrix Composite
open scoped ComplexOrder

noncomputable section

variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- The coherent recording map. The second output index is the outcome label. -/
def writer (K : I → Matrix N N ℂ) : Matrix (N × I) N ℂ :=
  Matrix.of fun x a => K x.2 x.1 a

/-- The joint state before the record is read. -/
def record (K : I → Matrix N N ℂ) (ρ : Matrix N N ℂ) :=
  writer K * ρ * (writer K)ᴴ

/-- The unnormalized system state in one record block. -/
def branch (K : I → Matrix N N ℂ) (ρ : Matrix N N ℂ) (i : I) :=
  (record K ρ).submatrix (fun a => (a, i)) (fun a => (a, i))

/-- Condition on a record label. The state theorems require positive probability. -/
def conditioned (K : I → Matrix N N ℂ) (ρ : Matrix N N ℂ) (i : I) :=
  (branch K ρ i).trace⁻¹ • branch K ρ i

omit [DecidableEq I] in
theorem writer_isometry (K : I → Matrix N N ℂ) (hc : ∑ i, (K i)ᴴ * K i = 1) :
    (writer K)ᴴ * writer K = 1 := by
  rw [← hc]
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, writer, conjTranspose_apply,
    Matrix.of_apply, Matrix.sum_apply]

omit [DecidableEq I] in
theorem record_state (K : I → Matrix N N ℂ) (hc : ∑ i, (K i)ᴴ * K i = 1)
    {ρ : Matrix N N ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (record K ρ).PosSemidef ∧ (record K ρ).trace = 1 := by
  refine ⟨hp.mul_mul_conjTranspose_same _, ?_⟩
  rw [record, trace_mul_cycle, writer_isometry K hc, Matrix.one_mul, ht]

omit [DecidableEq N] [Fintype I] [DecidableEq I] in
theorem branch_eq (K : I → Matrix N N ℂ) (ρ : Matrix N N ℂ) (i : I) :
    branch K ρ i = K i * ρ * (K i)ᴴ := by
  ext a b
  simp only [branch, record, submatrix_apply, Matrix.mul_apply, writer, Matrix.of_apply,
    conjTranspose_apply]

omit [DecidableEq N] [Fintype I] [DecidableEq I] in
theorem record_probability (K : I → Matrix N N ℂ) (ρ : Matrix N N ℂ) (i : I) :
    ptraceA (record K ρ) i i = (ρ * ((K i)ᴴ * K i)).trace := by
  change (branch K ρ i).trace = _
  rw [branch_eq, trace_mul_cycle, trace_mul_comm]

omit [DecidableEq N] [Fintype I] [DecidableEq I] in
theorem conditioned_state (K : I → Matrix N N ℂ) {ρ : Matrix N N ℂ} (hp : ρ.PosSemidef)
    (i : I) (h : 0 < (branch K ρ i).trace) :
    (conditioned K ρ i).PosSemidef ∧ (conditioned K ρ i).trace = 1 := by
  have hb : (branch K ρ i).PosSemidef := by
    rw [branch_eq]
    exact hp.mul_mul_conjTranspose_same _
  refine ⟨hb.smul (inv_nonneg.mpr h.le), ?_⟩
  rw [conditioned, trace_smul, smul_eq_mul, inv_mul_cancel₀ h.ne']

/-- A complete family of mutually orthogonal self-adjoint projections. -/
structure Projective (P : I → Matrix N N ℂ) : Prop where
  hermitian : ∀ i, (P i).IsHermitian
  idem : ∀ i, P i * P i = P i
  orthogonal : ∀ i j, i ≠ j → P i * P j = 0
  complete : ∑ i, P i = 1

namespace Projective

variable {P : I → Matrix N N ℂ} (h : Projective P)
include h
omit [DecidableEq I] in
theorem normalized : ∑ i, (P i)ᴴ * P i = 1 := by
  simp only [fun i => (h.hermitian i).eq, h.idem, h.complete]

omit [DecidableEq I] in
theorem branch_formula (ρ : Matrix N N ℂ) (i : I) :
    branch P ρ i = P i * ρ * P i := by
  rw [branch_eq, (h.hermitian i).eq]

omit [DecidableEq I] in
theorem forget_record (ρ : Matrix N N ℂ) :
    ptraceB (record P ρ) = ∑ i, P i * ρ * P i := by
  ext a b
  rw [ptraceB_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun M : Matrix N N ℂ => M a b)
    (h.branch_formula ρ i)

omit [DecidableEq I] in
theorem branch_trace (ρ : Matrix N N ℂ) (i : I) :
    (branch P ρ i).trace = (ρ * P i).trace := by
  rw [h.branch_formula, trace_mul_cycle, h.idem, trace_mul_comm]

/-- Reading the record gives label `i` with the trace-rule probability `tr(ρ Pᵢ)`, and
different labels do not interfere. The trace rule itself is the cited quantum theory. -/
theorem record_distribution (ρ : Matrix N N ℂ) :
    ptraceA (record P ρ) = diagonal (fun i => (ρ * P i).trace) := by
  ext i j
  rw [diagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact h.branch_trace ρ i
  rw [ite_eq_right hij]
  have eq : ptraceA (record P ρ) i j = (P i * ρ * (P j)ᴴ).trace := by
    simp only [ptraceA_apply, record, writer, Matrix.trace, diag_apply, Matrix.mul_apply,
      conjTranspose_apply, Matrix.of_apply]
  rw [eq, trace_mul_cycle, (h.hermitian j).eq, h.orthogonal j i (Ne.symm hij),
    Matrix.zero_mul, trace_zero]

omit [DecidableEq I] in
/-- The Lüders rule. With the choice `Kᵢ = Pᵢ`, the state given label `i` is
`Pᵢ ρ Pᵢ / tr(ρ Pᵢ)`. The choice is a model of the device, not a consequence of the odds
(`same_odds_different_states`). -/
theorem luders_rule (ρ : Matrix N N ℂ) (i : I) :
    conditioned P ρ i = (ρ * P i).trace⁻¹ • (P i * ρ * P i) := by
  rw [conditioned, h.branch_trace, h.branch_formula]

omit [DecidableEq I] in
theorem post_state {ρ : Matrix N N ℂ} (hp : ρ.PosSemidef) (i : I)
    (hi : 0 < (ρ * P i).trace) :
    (conditioned P ρ i).PosSemidef ∧ (conditioned P ρ i).trace = 1 :=
  conditioned_state P hp i (by rwa [h.branch_trace])

/-- A second measurement returns the same label with certainty and preserves
the conditional state, including when the projector has rank greater than one. -/
theorem repeatable {ρ : Matrix N N ℂ} (hp : ρ.PosSemidef) (i : I)
    (hi : 0 < (ρ * P i).trace) :
    (∀ j, (conditioned P ρ i * P j).trace = if i = j then 1 else 0) ∧
    conditioned P (conditioned P ρ i) i = conditioned P ρ i := by
  have ht := (h.post_state hp i hi).2
  have hr : conditioned P ρ i * P i = conditioned P ρ i := by
    rw [h.luders_rule, Matrix.smul_mul, Matrix.mul_assoc (P i * ρ), h.idem]
  have hl : P i * conditioned P ρ i = conditioned P ρ i := by
    rw [h.luders_rule, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.idem]
  constructor
  · intro j
    by_cases hj : i = j
    · subst j
      rw [hr, ht, ite_eq_left rfl]
    rw [ite_eq_right hj, ← hr, Matrix.mul_assoc, h.orthogonal i j hj, Matrix.mul_zero, trace_zero]
  · rw [h.luders_rule, hr, ht, hl, hr, inv_one, one_smul]

end Projective

/-- A projection and its complement, with true labeling the projection. -/
def binary (E : Matrix N N ℂ) (i : Bool) := if i then E else 1 - E

theorem binary_projective (E : Matrix N N ℂ) (hh : E.IsHermitian) (he : E * E = E) :
    Projective (binary E) := by
  constructor
  · intro i
    cases i <;> simp [binary, Matrix.IsHermitian, hh.eq]
  · intro i
    cases i <;> simp [binary, Matrix.mul_sub, Matrix.sub_mul, he]
  · intro i j hn
    cases i <;> cases j <;> simp_all [binary, Matrix.mul_sub, Matrix.sub_mul]
  · simp [binary]

private theorem rank_pos_of_trace_one (E : Matrix (Fin 2) (Fin 2) ℂ) (ht : E.trace = 1) :
    0 < E.rank := by
  by_contra! hz
  have h0 := Nat.eq_zero_of_le_zero hz
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
  have he : E = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVecLin_apply, h0, LinearMap.zero_apply, Matrix.zero_mulVec]
  simp [he] at ht

open Qubit

/-- A surface point on the Bloch ball gives a rank-one projector. -/
theorem qubit_rank_one (a b c : ℝ) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (ρ a b c).rank = 1 := by
  have he := (ρ_pure_iff a b c).mpr hn
  have h0 : ρ a b c * (1 - ρ a b c) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, he, sub_self]
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
  have h1 := rank_pos_of_trace_one _ (ρ_trace a b c)
  have h2 := rank_pos_of_trace_one (1 - ρ a b c) (by
    rw [trace_sub, ρ_trace, trace_one]
    norm_num)
  simp only [Fintype.card_fin] at hr
  omega

private theorem sandwich (E M : Matrix (Fin 2) (Fin 2) ℂ) (hd : E.det = 0) :
    E * M * E = (M * E).trace • E := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, trace, diag_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.zero_eta, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
  · linear_combination -(M 1 1) * hd
  · linear_combination M 0 1 * hd
  · linear_combination M 1 0 * hd
  · linear_combination -(M 0 0) * hd

/-- A normalized Bloch direction gives a two-outcome projective measurement.
The probability read from the record agrees with the ball's Born rule. -/
theorem qubit_record (x y z a b c : ℝ) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    let P := binary (ρ a b c)
    Projective P ∧ (P true).rank = 1 ∧
      ptraceA (record P (ρ x y z)) true true =
        (((1 + (x * a + y * b + z * c)) / 2 : ℝ) : ℂ) := by
  intro P
  have h := binary_projective _ (ρ_isHermitian a b c) ((ρ_pure_iff a b c).mpr hn)
  refine ⟨h, qubit_rank_one a b c hn, ?_⟩
  rw [show P = binary (ρ a b c) from rfl, h.record_distribution, diagonal_apply_eq]
  exact born_rule x y z a b c

/-- A successful rank-one qubit measurement prepares its own projector. -/
theorem qubit_update (M : Matrix (Fin 2) (Fin 2) ℂ) (a b c : ℝ)
    (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hp : 0 < (M * ρ a b c).trace) :
    conditioned (binary (ρ a b c)) M true = ρ a b c := by
  have h := binary_projective _ (ρ_isHermitian a b c) ((ρ_pure_iff a b c).mpr hn)
  have hd : (ρ a b c).det = 0 := by
    rw [ρ_det, show 1 - a ^ 2 - b ^ 2 - c ^ 2 = 0 by linarith]
    simp
  rw [h.luders_rule, show binary (ρ a b c) true = ρ a b c from rfl,
    sandwich _ _ hd, inv_smul_smul₀ hp.ne']

omit [Fintype I] [DecidableEq I] in
/-- A unitary change on the system after writing the label leaves every
record probability unchanged. -/
theorem same_odds (K : I → Matrix N N ℂ) (U : Matrix N N ℂ) (hu : Uᴴ * U = 1)
    (M : Matrix N N ℂ) (i : I) :
    ptraceA (record (fun j => U * K j) M) i i = ptraceA (record K M) i i := by
  rw [record_probability, record_probability, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]

omit [Fintype I] [DecidableEq I] in
theorem rotate_conditioned (K : I → Matrix N N ℂ) (U : Matrix N N ℂ) (hu : Uᴴ * U = 1)
    (M : Matrix N N ℂ) (i : I) :
    conditioned (fun j => U * K j) M i = U * conditioned K M i * Uᴴ := by
  have eq : branch (fun j => U * K j) M i = U * branch K M i * Uᴴ := by
    simp only [branch_eq, conjTranspose_mul, Matrix.mul_assoc]
  rw [conditioned, conditioned, eq, trace_mul_cycle, hu, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The odds alone do not force the Lüders update. Both recording maps are
isometries. On the same valid input, a certain outcome leaves different states. -/
theorem same_odds_different_states :
    ∃ P K : Bool → Matrix (Fin 2) (Fin 2) ℂ,
      Projective P ∧ (writer P)ᴴ * writer P = 1 ∧ (writer K)ᴴ * writer K = 1 ∧
      (∀ M i, ptraceA (record K M) i i = ptraceA (record P M) i i) ∧
      ∃ M, M.PosSemidef ∧ M.trace = 1 ∧ ptraceA (record P M) true true = 1 ∧
        conditioned K M true ≠ conditioned P M true := by
  let E := ρ 0 0 1
  let P := binary E
  have hn : (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 := by norm_num
  have he : E * E = E := (ρ_pure_iff 0 0 1).mpr hn
  have hp : Projective P := binary_projective E (ρ_isHermitian _ _ _) he
  have hu : σxᴴ * σx = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P, fun i => σx * P i, hp, writer_isometry P hp.normalized,
    writer_isometry _ ?_, same_odds P σx hu, E, (ρ_posSemidef_iff _ _ _).mpr hn.le,
    ρ_trace _ _ _, ?_, ?_⟩
  · simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc σxᴴ σx, hu,
      Matrix.one_mul, hp.normalized]
  · rw [hp.record_distribution, diagonal_apply_eq, show P true = E from rfl, he]
    exact ρ_trace _ _ _
  · have ht : 0 < (E * E).trace := by rw [he, ρ_trace]; exact zero_lt_one
    have post : conditioned P E true = E := qubit_update E 0 0 1 hn ht
    rw [rotate_conditioned _ _ hu, post]
    intro h
    have eq := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) h
    norm_num [E, ρ_eq, σx, Matrix.mul_apply, Fin.sum_univ_two] at eq

end

end Theory.Measurement
