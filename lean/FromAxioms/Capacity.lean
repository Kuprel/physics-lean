import Mathlib

/-!
# Quantum theory passes the tests of Part one

Part one of the page starts from five rules, A1 to A5, and ends with the textbook theory:
states are density matrices, reversible changes are unitary matrices, and probabilities come
from the trace rule. This file checks the other direction for some of those rules. It starts
from the textbook theory of a system with `N` levels and proves that the rules hold.

* A1, a finite capacity. `capacity_le`: no measurement tells more than `N` states of an
  `N`-level system apart perfectly. `capacity_attained`: `N` states can be told apart.
* A5 side, valid odds. `born_probability_valid`: the trace rule `P(E) = tr(ρE)` always returns
  a real number between 0 and 1. `probabilities_sum_to_one`: the chances of the outcomes of
  one measurement add up to 1.
* Reversible changes. `unitary_keeps_states`, `unitary_keeps_probabilities`: a unitary matrix
  sends states to states, keeps pure states pure, and changes no probability when the state
  and the measurement are changed together.
* Step 5. `chsh_product_states`, `chsh_separable`: a pair prepared without entanglement never
  beats the bound 2 in the CHSH game, even with shared randomness.

Conventions. A state is a matrix `ρ` that is positive semidefinite with trace 1. An outcome of
a measurement is a matrix `E` with `E` and `1 - E` positive semidefinite. A pure state is a
column of numbers `ψ`, and the chance of the outcome `E` in the state `ψ` is
`star ψ ⬝ᵥ (E *ᵥ ψ)`.
-/

namespace FromAxioms.Capacity

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## A1: an `N`-level system holds exactly `N` distinguishable states -/

/-- **A1, the upper bound.** Take a system with `N` levels, `k` pure states `ψ i`, and `k`
outcomes `E j` of one measurement. Suppose the measurement tells the states apart perfectly:
in the state `ψ i` the outcome `E i` is certain, and every other outcome is impossible. Then
`k ≤ N`. A system with `N` levels never holds more than `N` perfectly distinguishable
states. -/
theorem capacity_le {N k : ℕ} (ψ : Fin k → (Fin N → ℂ)) (E : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ j, (E j).PosSemidef)
    (hyes : ∀ i, star (ψ i) ⬝ᵥ (E i *ᵥ ψ i) = 1)
    (hno : ∀ i j, i ≠ j → star (ψ i) ⬝ᵥ (E j *ᵥ ψ i) = 0) : k ≤ N := by
  -- an impossible outcome sends the state to zero
  have hzero : ∀ i j, i ≠ j → E j *ᵥ ψ i = 0 := fun i j hij =>
    ((hE j).dotProduct_mulVec_zero_iff (ψ i)).mp (hno i j hij)
  -- a certain outcome does not
  have hne : ∀ j, E j *ᵥ ψ j ≠ 0 := by
    intro j h0
    have h1 := hyes j
    rw [h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  -- so no state is a combination of the others
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i, E j *ᵥ (c i • ψ i) = E j *ᵥ (c j • ψ j) :=
      Finset.sum_eq_single j
        (fun i _ hij => by rw [Matrix.mulVec_smul, hzero i j hij, smul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)
    have h1 : E j *ᵥ (∑ i, c i • ψ i) = c j • (E j *ᵥ ψ j) := by
      rw [Matrix.mulVec_sum, hsum, Matrix.mulVec_smul]
    rw [hc, Matrix.mulVec_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (hne j)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- **A1, the bound is reached.** A system with `N` levels has `N` states and one measurement
with `N` outcomes that tells them apart perfectly. The outcomes are valid: each is positive
and together they add up to the identity. With `capacity_le` this says that `N` levels means
exactly `N` perfectly distinguishable states, as A1 asks. -/
theorem capacity_attained (N : ℕ) :
    ∃ (ψ : Fin N → (Fin N → ℂ)) (E : Fin N → Matrix (Fin N) (Fin N) ℂ),
      (∀ j, (E j).PosSemidef) ∧ (∑ j, E j = 1) ∧
      (∀ i, star (ψ i) ⬝ᵥ (E i *ᵥ ψ i) = 1) ∧
      (∀ i j, i ≠ j → star (ψ i) ⬝ᵥ (E j *ᵥ ψ i) = 0) := by
  have key : ∀ i j : Fin N,
      star (Pi.single i (1 : ℂ) : Fin N → ℂ) ⬝ᵥ
          (Matrix.single j j (1 : ℂ) *ᵥ (Pi.single i (1 : ℂ) : Fin N → ℂ))
        = if i = j then 1 else 0 := by
    intro i j
    rw [Matrix.single_mulVec_eq, dotProduct_smul, dotProduct_single_one]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  refine ⟨fun i => Pi.single i 1, fun j => Matrix.single j j 1, ?_, Matrix.sum_single_one,
    ?_, ?_⟩
  · intro j
    show (Matrix.single j j (1 : ℂ)).PosSemidef
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal fun l => ?_
    by_cases h : l = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · intro i
    exact (key i i).trans (if_pos rfl)
  · intro i j hij
    exact (key i j).trans (if_neg hij)

/-! ## The trace rule gives valid odds -/

section Born

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the product of two positive matrices is a real number that is not negative.
This is the fact behind every probability in quantum theory. -/
theorem trace_mul_posSemidef_nonneg (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hE : E.PosSemidef) : 0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have h1 : (ρ * (star B * B)).trace = (B * ρ * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * Bᴴ) B,
      ← Matrix.mul_assoc]
  have h2 : 0 ≤ (B * ρ * Bᴴ).trace := (hρ.mul_mul_conjTranspose_same B).trace_nonneg
  rw [h1]
  exact ⟨(Complex.nonneg_iff.mp h2).1, (Complex.nonneg_iff.mp h2).2.symm⟩

/-- **The trace rule is a valid rule for odds.** Let `ρ` be a state and `E` an outcome of a
measurement. Then `P(E) = tr(ρ E)` is a real number between 0 and 1. -/
theorem born_probability_valid (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).re ≤ 1 ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg ρ E hρ hE
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg ρ (1 - E) hρ hE1
  have h4 : (ρ * (1 - E)).trace = 1 - (ρ * E).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  rw [h4, Complex.sub_re, Complex.one_re] at h3
  exact ⟨h1, by linarith, h2⟩

/-- **The odds of one measurement add up to one.** If the outcomes `E a` of a measurement add
up to the identity, their chances in any state add up to 1. -/
theorem probabilities_sum_to_one {ι : Type*} [Fintype ι] (ρ : Matrix n n ℂ)
    (htr : ρ.trace = 1) (E : ι → Matrix n n ℂ) (hsum : ∑ a, E a = 1) :
    ∑ a, (ρ * E a).trace = 1 := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one, htr]

/-! ## Reversible changes keep states valid -/

/-- **A reversible change sends states to states.** Let `U` be unitary and `ρ` a state. Then
`U ρ Uᴴ` is again a state. It also has the same purity `tr(ρ²)`, so a pure state stays pure
and a mixed state stays mixed. -/
theorem unitary_keeps_states (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (U * ρ * Uᴴ).PosSemidef ∧ (U * ρ * Uᴴ).trace = 1 ∧
      ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)).trace = (ρ * ρ).trace := by
  refine ⟨hρ.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, htr]
  · have h : U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * (ρ * ρ) * Uᴴ := by
      calc U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (ρ * ρ) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U ρ ρ]
    rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- **A reversible change alters no probability.** Change the state and the measurement by the
same unitary matrix. Every chance stays what it was. -/
theorem unitary_keeps_probabilities (U ρ E : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (U * ρ * Uᴴ * (U * E * Uᴴ)).trace = (ρ * E).trace := by
  have h : U * ρ * Uᴴ * (U * E * Uᴴ) = U * (ρ * E) * Uᴴ := by
    calc U * ρ * Uᴴ * (U * E * Uᴴ) = U * ρ * (Uᴴ * U) * E * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (ρ * E) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U ρ E]
  rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- A yes-or-no question has an average between -1 and 1. Here `A` is an observable with
readings `+1` and `-1` (it is Hermitian and squares to one) and `α` is a state. The average
`tr(α A)` is a real number of size at most one. -/
theorem expectation_bound (α A : Matrix n n ℂ) (hα : α.PosSemidef) (htr : α.trace = 1)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    |((α * A).trace).re| ≤ 1 ∧ ((α * A).trace).im = 0 := by
  have hminus : (1 - A)ᴴ * (1 - A) = (1 - A) + (1 - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  have hplus : (1 + A)ᴴ * (1 + A) = (1 + A) + (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 - A))
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 + A))
  have tminus : (α * ((1 - A) + (1 - A))).trace
      = (1 - (α * A).trace) + (1 - (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  have tplus : (α * ((1 + A) + (1 + A))).trace
      = (1 + (α * A).trace) + (1 + (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr]
  rw [hminus, tminus, Complex.add_re, Complex.sub_re, Complex.one_re] at h1
  rw [hminus, tminus, Complex.add_im, Complex.sub_im, Complex.one_im] at h2
  rw [hplus, tplus, Complex.add_re, Complex.add_re, Complex.one_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

omit [DecidableEq n] in
/-- Mixing cannot raise an average. If every state `ρ k` of a list gives an average of size
at most `c` for the quantity `C`, so does any mixture of the list with weights `p k`. -/
theorem mixture_bound {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (ρ : κ → Matrix n n ℂ) (C : Matrix n n ℂ) (c : ℝ)
    (h : ∀ k, |((ρ k * C).trace).re| ≤ c) :
    |(((∑ k, p k • ρ k) * C).trace).re| ≤ c := by
  have hsum : (((∑ k, p k • ρ k) * C).trace).re = ∑ k, p k * ((ρ k * C).trace).re := by
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [hsum]
  calc |∑ k, p k * ((ρ k * C).trace).re| ≤ ∑ k, |p k * ((ρ k * C).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k * c := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hp k)]
        exact mul_le_mul_of_nonneg_left (h k) (hp k)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

end Born

/-! ## Step 5: without entanglement the CHSH bound holds -/

/-- The CHSH bound for four numbers. If `a`, `a'`, `b`, `b'` all have size at most one, the
CHSH combination has size at most two. -/
theorem chsh_real (a a' b b' : ℝ) (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1)
    (hb' : |b'| ≤ 1) : |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  have h1 : |a * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h2 : |a' * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha'
  have h3 : |b + b'| + |b - b'| ≤ 2 := by
    rw [abs_le] at hb hb'
    rcases abs_cases (b + b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b - b') with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have e : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

section CHSH

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- For a pair of systems prepared separately, the average of a product is the product of the
averages. -/
theorem trace_kronecker_mul (α A : Matrix m m ℂ) (β B : Matrix n n ℂ) :
    ((α ⊗ₖ β) * (A ⊗ₖ B)).trace = (α * A).trace * (β * B).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- **No entanglement, no violation: product states.** Alice holds a state `α` and Bob holds
a state `β`, prepared separately. Each of them picks one of two yes-or-no measurements with
readings `+1` and `-1`. Then the CHSH combination of the four average products has size at
most 2. -/
theorem chsh_product_states (α : Matrix m m ℂ) (β : Matrix n n ℂ)
    (hα : α.PosSemidef) (hαtr : α.trace = 1) (hβ : β.PosSemidef) (hβtr : β.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  obtain ⟨ha₀, ia₀⟩ := expectation_bound α A₀ hα hαtr hA₀ hA₀sq
  obtain ⟨ha₁, ia₁⟩ := expectation_bound α A₁ hα hαtr hA₁ hA₁sq
  obtain ⟨hb₀, ib₀⟩ := expectation_bound β B₀ hβ hβtr hB₀ hB₀sq
  obtain ⟨hb₁, ib₁⟩ := expectation_bound β B₁ hβ hβtr hB₁ hB₁sq
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, trace_kronecker_mul, trace_kronecker_mul, trace_kronecker_mul,
      trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- **No entanglement, no violation: mixtures.** Let the pair be in any mixture of separately
prepared states: with chance `p k` Alice holds `α k` and Bob holds `β k`. This covers every
preparation that uses shared randomness and no entanglement. Then the CHSH combination still
has size at most 2. Step 5's quantum value `2√2` therefore needs entanglement. -/
theorem chsh_separable {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ)
    (hα : ∀ k, (α k).PosSemidef) (hαtr : ∀ k, (α k).trace = 1)
    (hβ : ∀ k, (β k).PosSemidef) (hβtr : ∀ k, (β k).trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((∑ k, p k • (α k ⊗ₖ β k)) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  mixture_bound p hp hp1 (fun k => α k ⊗ₖ β k) _ 2 fun k =>
    chsh_product_states (α k) (β k) (hα k) (hαtr k) (hβ k) (hβtr k) A₀ A₁ B₀ B₁
      hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

end CHSH

end FromAxioms.Capacity
