import Mathlib
import FromAxioms.Capacity
import FromAxioms.Composite
import FromAxioms.Locc

/-!
# The entropy of a state is the Shannon entropy of its odds

`shannon k p` is `-k` times the sum of `p i * log (p i)`. The logarithm is the
natural logarithm, so Boltzmann's constant `k` carries the choice of units.
`Real.log 0 = 0`, and a missing outcome adds nothing.

* `uniform_entropy`: `W` equally likely outcomes have entropy `k log W`.
* `shannon_le_log`, `shannon_eq_log_iff`: for any odds on `W` outcomes the
  entropy is at most `k log W`, with equality exactly when the outcomes are
  equally likely. The constant `k` is positive.
* `state_entropy_eq_shannon`: the entropy of a state for one measurement is
  that Shannon entropy of the measurement's odds.
* `equal_levels_entropy`: the mixture that weights `W` levels equally, read by
  the level measurement, has entropy `k log W`.
* `state_entropy_le`, `state_entropy_eq_iff`: the same bound for the odds of
  any state and any measurement. The odds are the trace rule, and they add up
  to one by `Capacity.probabilities_sum_to_one`.
* `shannon_perm`: a permutation of the outcomes leaves the entropy fixed.
* `shannon_blockSum_le`: grouping the outcomes into blocks does not raise the
  entropy. The entropy of the block sums is at most the entropy of the list.
* `vonNeumann`: the entropy `S = -k tr(ρ log ρ)` of a matrix. The logarithm is
  the continuous functional calculus, and `Real.log 0 = 0`.
* `vonNeumann_eq_shannon`: for a positive semidefinite matrix this is the
  Shannon entropy of its eigenvalues.
* `vonNeumann_unitary`: a unitary change leaves that entropy fixed.
* `vonNeumann_blockSum_le`: grouping those eigenvalues into blocks does not
  raise it. The entropy of the block sums is at most the von Neumann entropy.
* `shannon_mul`: the entropy of a product table is the sum of the two
  entropies.
* `shannon_subadd`, `shannon_subadd_eq_iff`: a joint table has entropy at most
  the sum of the entropies of its row and column sums, with equality exactly
  when the table is a product. The constant `k` is positive.
* `vonNeumann_le_diag`, `vonNeumann_eq_diag_iff`: the von Neumann entropy is
  at most the Shannon entropy of the diagonal entries. A unitary change reads
  the same bound in any orthonormal basis. The entropies agree exactly when
  the matrix is diagonal in that basis, and `k` is positive.
* `vonNeumann_subadd`, `vonNeumann_subadd_eq_iff`: for a state on a product,
  `S(ρ) ≤ S(ρA) + S(ρB)`, with equality exactly for `ρ = ρA ⊗ ρB`. Here `ρA`
  is `ptraceB ρ` and `ρB` is `ptraceA ρ`. The constant `k` is positive.
* `singlet_entropy`, `singlet_reduced_entropy`: the singlet has entropy zero,
  and each reduced state has entropy `k log 2`.
-/

namespace FromAxioms.Shannon

open Matrix Real
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The Shannon entropy of a list of odds `p`. -/
noncomputable def shannon (k : ℝ) (p : ι → ℝ) : ℝ :=
  -k * ∑ i, p i * log (p i)

/-- The entropy of a state for one measurement: the Shannon entropy of the
odds `tr(ρ E a)`. -/
noncomputable def stateEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) : ℝ :=
  shannon k (fun a => ((ρ * E a).trace).re)

/-- A list of odds that adds up to one lives on a positive number of outcomes. -/
private theorem card_pos_of_sum_one {p : ι → ℝ} (hsum : ∑ i, p i = 1) :
    0 < Fintype.card ι := by
  have hne : Nonempty ι := by
    by_contra h
    have hempty : IsEmpty ι := ⟨fun i => h ⟨i⟩⟩
    have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hempty
    rw [huniv, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  exact Fintype.card_pos_iff.mpr hne

/-- **Equally likely outcomes.** `W` outcomes, each of weight `1/W`, have Shannon
entropy `k log W`. -/
theorem uniform_entropy (k : ℝ) (hι : 0 < Fintype.card ι) :
    shannon k (fun _ : ι => 1 / (Fintype.card ι : ℝ)) =
      k * log (Fintype.card ι) := by
  unfold shannon
  have hW0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hlog : log (1 / (Fintype.card ι : ℝ)) = -log (Fintype.card ι) := by
    rw [log_div one_ne_zero hW0, log_one, zero_sub]
  have hterm : ∀ i : ι,
      (1 / (Fintype.card ι : ℝ)) * log (1 / (Fintype.card ι : ℝ)) =
        -(log (Fintype.card ι) / (Fintype.card ι : ℝ)) := by
    intro _
    rw [hlog]
    ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hsum : (Fintype.card ι : ℝ) *
      -(log (Fintype.card ι) / (Fintype.card ι : ℝ)) =
      -log (Fintype.card ι) := by
    rw [mul_neg, mul_div_cancel₀ _ hW0]
  rw [hsum]
  ring

/-- One outcome contributes at least `p - 1/W` to `p log p + p log W`. -/
private theorem entropyTerm_le (W : ℕ) (hW : 0 < W) {p : ℝ} (hp : 0 ≤ p) :
    p - 1 / (W : ℝ) ≤ p * log p + p * log (W : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [log_zero, zero_mul, add_zero, zero_sub]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg W))
  · have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hpos : 0 < p * (W : ℝ) := mul_pos hp (Nat.cast_pos.mpr hW)
    have hineq := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hp.le
    have hbound : -(p * log (p * (W : ℝ))) ≤ 1 / (W : ℝ) - p := by
      calc
        -(p * log (p * (W : ℝ))) = p * -log (p * (W : ℝ)) := by ring
        _ ≤ p * ((p * (W : ℝ))⁻¹ - 1) := hmul
        _ = p * (p * (W : ℝ))⁻¹ - p := by ring
        _ = (W : ℝ)⁻¹ - p := by rw [mul_inv, mul_inv_cancel_left₀ hp.ne']
        _ = 1 / (W : ℝ) - p := by rw [one_div]
    have hlog : log (p * (W : ℝ)) = log p + log (W : ℝ) := log_mul hp.ne' hW0
    have hmain : p - 1 / (W : ℝ) ≤ p * log (p * (W : ℝ)) := by linarith
    rw [hlog, mul_add] at hmain
    exact hmain

/-- Equality holds for one outcome exactly at the equal weight `1/W`. -/
private theorem entropyTerm_eq_iff (W : ℕ) (hW : 0 < W) {p : ℝ} (hp : 0 ≤ p) :
    p * log p + p * log (W : ℝ) = p - 1 / (W : ℝ) ↔ p = 1 / (W : ℝ) := by
  constructor
  · intro hEq
    rcases hp.eq_or_lt with rfl | hp
    · have h0 : (0 : ℝ) = -(1 / (W : ℝ)) := by
        simpa [log_zero, zero_mul, add_zero] using hEq
      exact absurd (by linarith : (1 : ℝ) / W = 0)
        (one_div_ne_zero (Nat.cast_ne_zero.mpr hW.ne'))
    · have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
      have hpos : 0 < p * (W : ℝ) := mul_pos hp (Nat.cast_pos.mpr hW)
      have hlog : log (p * (W : ℝ)) = log p + log (W : ℝ) :=
        log_mul hp.ne' hW0
      have hmul : p * log (p * (W : ℝ)) = p - 1 / (W : ℝ) := by
        rw [hlog, mul_add]
        exact hEq
      have hquot : log (p * (W : ℝ)) = (p - 1 / (W : ℝ)) / p := by
        have hcancel : log (p * (W : ℝ)) = p * log (p * (W : ℝ)) / p :=
          (mul_div_cancel_left₀ _ hp.ne').symm
        rw [hcancel, hmul]
      have hrhs : (p - 1 / (W : ℝ)) / p = 1 - (p * (W : ℝ))⁻¹ := by
        calc
          (p - 1 / (W : ℝ)) / p = p / p - (1 / (W : ℝ)) / p := by ring
          _ = 1 - (1 / (W : ℝ)) / p := by rw [div_self hp.ne']
          _ = 1 - 1 / ((W : ℝ) * p) := by rw [div_div]
          _ = 1 - ((W : ℝ) * p)⁻¹ := by rw [one_div]
          _ = 1 - (p * (W : ℝ))⁻¹ := by rw [mul_comm]
      have hinvlog : log (p * (W : ℝ))⁻¹ = (p * (W : ℝ))⁻¹ - 1 := by
        have hform : log (p * (W : ℝ)) = 1 - (p * (W : ℝ))⁻¹ := by
          rw [hquot, hrhs]
        rw [log_inv, hform]
        ring
      have hx : 0 < (p * (W : ℝ))⁻¹ := inv_pos.mpr hpos
      have hinv : (p * (W : ℝ))⁻¹ = 1 := by
        by_contra hne
        exact absurd hinvlog (ne_of_lt (log_lt_sub_one_of_pos hx hne))
      rw [eq_div_iff hW0]
      exact inv_eq_one.mp hinv
  · rintro rfl
    have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hlog : log (1 / (W : ℝ)) = -log (W : ℝ) := by
      rw [log_div one_ne_zero hW0, log_one, zero_sub]
    rw [hlog]
    ring

private noncomputable def gap (p : ι → ℝ) (i : ι) : ℝ :=
  p i * log (p i) + p i * log (Fintype.card ι : ℝ) -
    (p i - 1 / (Fintype.card ι : ℝ))

private theorem gap_sum (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, gap p i = (∑ i, p i * log (p i)) + log (Fintype.card ι : ℝ) := by
  have hW : 0 < Fintype.card ι := card_pos_of_sum_one hsum
  have hW0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hsplit : ∑ i, gap p i =
      (∑ i, p i * log (p i)) + (∑ i, p i * log (Fintype.card ι : ℝ)) -
        ∑ i, (p i - 1 / (Fintype.card ι : ℝ)) := by
    simp only [gap]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmul : ∑ i, p i * log (Fintype.card ι : ℝ) = log (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsub : ∑ i, (p i - 1 / (Fintype.card ι : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one_div_cancel hW0, sub_self]
  rw [hsplit, hmul, hsub, sub_zero]

private theorem gap_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i : ι) : 0 ≤ gap p i := by
  have hW : 0 < Fintype.card ι := card_pos_of_sum_one hsum
  unfold gap
  linarith [entropyTerm_le (Fintype.card ι) hW (hp i)]

/-- **The entropy is at most `k log W`.** The odds are nonnegative and add up to
one, and `k` is positive. `W` is the number of outcomes. -/
theorem shannon_le_log (k : ℝ) (p : ι → ℝ) (hk : 0 < k) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    shannon k p ≤ k * log (Fintype.card ι) := by
  have hnn : 0 ≤ ∑ i, gap p i :=
    Finset.sum_nonneg fun i _ => gap_nonneg p hp hsum i
  rw [gap_sum p hsum] at hnn
  have hs : -(∑ i, p i * log (p i)) ≤ log (Fintype.card ι) := by linarith
  unfold shannon
  calc
    -k * ∑ i, p i * log (p i) = k * -(∑ i, p i * log (p i)) := by ring
    _ ≤ k * log (Fintype.card ι) := mul_le_mul_of_nonneg_left hs hk.le

/-- **Equality exactly for equal odds.** Under the same hypotheses, the entropy
equals `k log W` exactly when every outcome has weight `1/W`. -/
theorem shannon_eq_log_iff (k : ℝ) (p : ι → ℝ) (hk : 0 < k) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    shannon k p = k * log (Fintype.card ι) ↔
      ∀ i, p i = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · intro hEq
    have hs : ∑ i, p i * log (p i) = -log (Fintype.card ι) := by
      unfold shannon at hEq
      apply mul_left_cancel₀ (ne_of_gt hk)
      calc
        k * ∑ i, p i * log (p i) = -(-k * ∑ i, p i * log (p i)) := by ring
        _ = -(k * log (Fintype.card ι)) := by rw [hEq]
        _ = k * -log (Fintype.card ι) := by ring
    have hzero : ∑ i, gap p i = 0 := by
      rw [gap_sum p hsum, hs]
      ring
    have hgi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => gap_nonneg p hp hsum i).mp hzero
    intro i
    have hterm : p i * log (p i) + p i * log (Fintype.card ι : ℝ) =
        p i - 1 / (Fintype.card ι : ℝ) := by
      have h0 : gap p i = 0 := hgi i (Finset.mem_univ i)
      unfold gap at h0
      linarith
    exact (entropyTerm_eq_iff _ (card_pos_of_sum_one hsum) (hp i)).mp hterm
  · intro h
    have hp' : p = fun _ => 1 / (Fintype.card ι : ℝ) := funext h
    rw [hp']
    exact uniform_entropy k (card_pos_of_sum_one hsum)

/-- The entropy of a state for one measurement is the Shannon entropy of its odds. This holds
by definition (the proof is `rfl`): it only unfolds `stateEntropy`, so it checks nothing.
The facts with content are `measurement_odds` (the odds are probabilities) and the bounds on
`shannon` below. -/
theorem state_entropy_eq_shannon {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) :
    stateEntropy k ρ E = shannon k (fun a => ((ρ * E a).trace).re) := rfl

/-- The odds of one measurement on a state are nonnegative and add up to one. -/
theorem measurement_odds {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    (∀ a, 0 ≤ ((ρ * E a).trace).re) ∧ ∑ a, ((ρ * E a).trace).re = 1 := by
  have hpos : ∀ a, 0 ≤ ((ρ * E a).trace).re :=
    fun a => (Capacity.trace_mul_posSemidef_nonneg ρ (E a) hρ (hE a)).1
  refine ⟨hpos, ?_⟩
  have hcomplex := Capacity.probabilities_sum_to_one ρ htr E hsum
  have hz : ∀ a, (ρ * E a).trace = ↑(((ρ * E a).trace).re) := by
    intro a
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact (Capacity.trace_mul_posSemidef_nonneg ρ (E a) hρ (hE a)).2
  rw [Finset.sum_congr rfl (fun a _ => hz a), ← Complex.ofReal_sum] at hcomplex
  exact Complex.ofReal_injective (hcomplex.trans Complex.ofReal_one.symm)

/-- **A state's entropy is at most `k log W`.** `W` is the number of outcomes of
the measurement. -/
theorem state_entropy_le {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (hk : 0 < k) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    stateEntropy k ρ E ≤ k * log (Fintype.card ι) := by
  have hodds := measurement_odds ρ hρ htr E hE hsum
  simpa [stateEntropy] using
    shannon_le_log k (fun a => ((ρ * E a).trace).re) hk hodds.1 hodds.2

/-- **Equality exactly when the state's outcomes are equally likely.** -/
theorem state_entropy_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (hk : 0 < k) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    stateEntropy k ρ E = k * log (Fintype.card ι) ↔
      ∀ a, ((ρ * E a).trace).re = 1 / (Fintype.card ι : ℝ) := by
  have hodds := measurement_odds ρ hρ htr E hE hsum
  simpa [stateEntropy] using
    shannon_eq_log_iff k (fun a => ((ρ * E a).trace).re) hk hodds.1 hodds.2

private theorem one_div_nat_cast (W : ℕ) :
    (1 / (W : ℂ)) = (↑(1 / (W : ℝ)) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]

private theorem one_div_nat_nonneg (W : ℕ) : 0 ≤ (1 / (W : ℂ)) := by
  rw [one_div_nat_cast W]
  exact Complex.zero_le_real.mpr (div_nonneg zero_le_one (Nat.cast_nonneg _))

private theorem one_div_nat_re (W : ℕ) : (1 / (W : ℂ)).re = 1 / (W : ℝ) := by
  rw [one_div_nat_cast W, Complex.ofReal_re]

/-- The mixture that gives each of `W` levels the weight `1/W`. -/
noncomputable def equalLevels (W : ℕ) : Matrix (Fin W) (Fin W) ℂ :=
  (1 / (W : ℂ)) • 1

/-- The measurement that reads which of the `W` levels the system is in. -/
noncomputable def levelRead (W : ℕ) : Fin W → Matrix (Fin W) (Fin W) ℂ :=
  fun j => single j j 1

private theorem equalLevels_state (W : ℕ) (hW : 0 < W) :
    (equalLevels W).PosSemidef ∧ (equalLevels W).trace = 1 := by
  refine ⟨PosSemidef.one.smul (one_div_nat_nonneg W), ?_⟩
  rw [equalLevels, trace_smul, trace_one, Fintype.card_fin]
  change (1 / (W : ℂ)) * (W : ℂ) = 1
  exact div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr hW.ne')

private theorem levelRead_posSemidef (W : ℕ) (j : Fin W) :
    (levelRead W j).PosSemidef := by
  unfold levelRead
  rw [← diagonal_single]
  refine PosSemidef.diagonal fun l => ?_
  by_cases h : l = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem equalLevels_odds (W : ℕ) (j : Fin W) :
    ((equalLevels W * levelRead W j).trace).re = 1 / (W : ℝ) := by
  unfold equalLevels levelRead
  rw [smul_mul, one_mul, trace_smul, trace_single_eq_same]
  change ((1 / (W : ℂ)) * (1 : ℂ)).re = 1 / (W : ℝ)
  rw [mul_one, one_div_nat_re W]

/-- **A permutation of the outcomes leaves the entropy fixed.** -/
theorem shannon_perm (k : ℝ) (p : ι → ℝ) (σ : Equiv.Perm ι) :
    shannon k (p ∘ σ) = shannon k p := by
  unfold shannon
  congr 1
  exact Equiv.sum_comp σ fun j => p j * log (p j)

/-- The odds of one block: the sum of the odds of the outcomes sent there. -/
noncomputable def blockSum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (p : ι → ℝ) (b : κ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = b), p i

/-- **Grouping outcomes does not raise the entropy.** `f` sorts the outcomes into
blocks. The entropy of the block sums is at most the entropy of the original
list. `k` is positive and the odds are nonnegative. -/
theorem shannon_blockSum_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : ℝ) (hk : 0 < k) (f : ι → κ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    shannon k (blockSum f p) ≤ shannon k p := by
  have hterm : ∀ i, p i * log (p i) ≤ p i * log (blockSum f p (f i)) := by
    intro i
    rcases (hp i).eq_or_lt with h0 | hpi
    · rw [← h0]
      simp [log_zero, zero_mul]
    · have hmem : i ∈ Finset.univ.filter (fun j => f j = f i) := by simp
      have hle : p i ≤ blockSum f p (f i) :=
        Finset.single_le_sum (fun j _ => hp j) hmem
      have hq : 0 < blockSum f p (f i) := lt_of_lt_of_le hpi hle
      have hlog : log (p i) ≤ log (blockSum f p (f i)) :=
        (log_le_log_iff hpi hq).mpr hle
      exact mul_le_mul_of_nonneg_left hlog hpi.le
  have hsum : ∑ i, p i * log (p i) ≤
      ∑ i, p i * log (blockSum f p (f i)) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hgroup : ∑ i, p i * log (blockSum f p (f i)) =
      ∑ b, blockSum f p b * log (blockSum f p b) := by
    have hinner : ∀ b, blockSum f p b * log (blockSum f p b) =
        ∑ i ∈ Finset.univ.filter (fun i => f i = b),
          p i * log (blockSum f p (f i)) := by
      intro b
      have hconst :
          (∑ i ∈ Finset.univ.filter (fun i => f i = b),
            p i * log (blockSum f p (f i))) =
          (∑ i ∈ Finset.univ.filter (fun i => f i = b),
            p i * log (blockSum f p b)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hf : f i = b := (Finset.mem_filter.mp hi).2
        rw [hf]
      rw [hconst, ← Finset.sum_mul]
      unfold blockSum
      rfl
    simp_rw [hinner]
    exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ _)
      (fun i => p i * log (blockSum f p (f i)))).symm
  have hneg : -k ≤ 0 := neg_nonpos.mpr hk.le
  unfold shannon
  calc
    -k * ∑ b, blockSum f p b * log (blockSum f p b)
        = -k * ∑ i, p i * log (blockSum f p (f i)) := by rw [hgroup]
    _ ≤ -k * ∑ i, p i * log (p i) :=
      mul_le_mul_of_nonpos_left hsum hneg

/-- **`W` equally likely levels have entropy `k log W`.** The state is the equal
mixture of the levels, and the measurement reads the level. -/
theorem equal_levels_entropy (k : ℝ) (W : ℕ) (hW : 0 < W) :
    stateEntropy k (equalLevels W) (levelRead W) = k * log (W : ℝ) := by
  have hodds : (fun j => ((equalLevels W * levelRead W j).trace).re) =
      fun _ : Fin W => 1 / (W : ℝ) := by
    funext j
    exact equalLevels_odds W j
  unfold stateEntropy
  rw [hodds]
  simpa [Fintype.card_fin] using
    uniform_entropy (ι := Fin W) k (by simpa [Fintype.card_fin] using hW)

/-- The von Neumann entropy `S = -k tr(ρ log ρ)`.

`cfc Real.log ρ` is the continuous functional calculus. On a zero eigenvalue,
`Real.log 0 = 0`, so that level adds nothing, as a missing outcome does in
`shannon`. -/
noncomputable def vonNeumann {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  -k * ((ρ * cfc Real.log ρ).trace).re

/-- The trace `tr(ρ log ρ)` is the sum of `λ log λ` over the eigenvalues. -/
private theorem mul_log_trace_re {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    ((ρ * cfc Real.log ρ).trace).re =
      ∑ i, hρ.isHermitian.eigenvalues i * log (hρ.isHermitian.eigenvalues i) := by
  let h := hρ.isHermitian
  let U := h.eigenvectorUnitary
  let eig := h.eigenvalues
  have hlog : cfc Real.log ρ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ log ∘ eig)) := by
    rw [h.cfc_eq Real.log]
    unfold IsHermitian.cfc
    rfl
  have hspec : ρ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ eig)) :=
    h.spectral_theorem
  rw [hlog]
  conv_lhs => rw [hspec]
  rw [← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self U, one_mul, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← RCLike.ofReal_mul]
  rfl

/-- **The von Neumann entropy is the Shannon entropy of the eigenvalues.** -/
theorem vonNeumann_eq_shannon {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    vonNeumann k ρ = shannon k hρ.isHermitian.eigenvalues := by
  unfold vonNeumann shannon
  rw [mul_log_trace_re hρ]

/-- **A unitary change leaves the von Neumann entropy fixed.** -/
theorem vonNeumann_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (U : Matrix.unitaryGroup n ℂ) :
    vonNeumann k ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)) =
      vonNeumann k ρ := by
  let σ : Matrix n n ℂ := (U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)
  have hUnit : IsUnit (U : Matrix n n ℂ) := (Unitary.toUnits U).isUnit
  have hσ : σ.PosSemidef := hUnit.posSemidef_star_right_conjugate_iff.mpr hρ
  have hchar : σ.charpoly = ρ.charpoly := by
    dsimp [σ]
    rw [charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self U, one_mul]
  have hev :
      hσ.isHermitian.eigenvalues = hρ.isHermitian.eigenvalues :=
    (hσ.isHermitian.eigenvalues_eq_eigenvalues_iff hρ.isHermitian).mpr hchar
  rw [vonNeumann_eq_shannon k hσ, vonNeumann_eq_shannon k hρ, hev]

/-- **Grouping the eigenvalues into blocks does not raise the entropy.**
The eigenvalues are the odds of the levels of `ρ`. The Shannon entropy of the
block sums is at most the von Neumann entropy. `k` is positive. -/
theorem vonNeumann_blockSum_le {n : Type*} [Fintype n] [DecidableEq n]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (f : n → κ) :
    shannon k (blockSum f hρ.isHermitian.eigenvalues) ≤ vonNeumann k ρ := by
  rw [vonNeumann_eq_shannon k hρ]
  exact shannon_blockSum_le k hk f hρ.isHermitian.eigenvalues
    fun i => hρ.eigenvalues_nonneg i

section Subadditivity

variable {κ : Type*} [Fintype κ]

/-- `x log y ≤ x log x + y - x` when `x ≥ 0` and `y > 0`. -/
private theorem mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y ≤ x * log x + y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [log_zero] using hy.le
  · have hsub := self_sub_one_le_mul_log (div_nonneg hx.le hy.le)
    have hlog : log (x / y) = log x - log y := log_div hx.ne' hy.ne'
    have hmul := mul_le_mul_of_nonneg_left hsub hy.le
    have hleft : y * (x / y - 1) = x - y := by
      rw [mul_sub, mul_one, mul_div_cancel₀ x hy.ne']
    have hright : y * (x / y * log (x / y)) = x * log (x / y) := by
      rw [← mul_assoc, mul_div_cancel₀ x hy.ne']
    have hre : x - y ≤ x * log x - x * log y := by
      calc
        x - y = y * (x / y - 1) := hleft.symm
        _ ≤ y * (x / y * log (x / y)) := hmul
        _ = x * log (x / y) := hright
        _ = x * (log x - log y) := by rw [hlog]
        _ = x * log x - x * log y := by ring
    linarith

/-- The same comparison is an equality exactly when `x = y`. -/
private theorem mul_log_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y = x * log x + y - x ↔ x = y := by
  constructor
  · intro hEq
    rcases hx.eq_or_lt with rfl | hx
    · have : (0 : ℝ) = y := by simpa [log_zero] using hEq
      exact absurd this.symm hy.ne'
    · have ht : 0 < x / y := div_pos hx hy
      have hre_lt : x / y ≠ 1 → x * log y < x * log x + y - x := by
        intro hne
        have hsub := self_sub_one_lt_mul_log ht.le hne
        have hlog : log (x / y) = log x - log y := log_div hx.ne' hy.ne'
        have hmul := mul_lt_mul_of_pos_left hsub hy
        have hleft : y * (x / y - 1) = x - y := by
          rw [mul_sub, mul_one, mul_div_cancel₀ x hy.ne']
        have hright : y * (x / y * log (x / y)) = x * log (x / y) := by
          rw [← mul_assoc, mul_div_cancel₀ x hy.ne']
        have hre : x - y < x * log x - x * log y := by
          calc
            x - y = y * (x / y - 1) := hleft.symm
            _ < y * (x / y * log (x / y)) := hmul
            _ = x * log (x / y) := hright
            _ = x * (log x - log y) := by rw [hlog]
            _ = x * log x - x * log y := by ring
        linarith
      have hxy : x / y = 1 := by
        by_contra hne
        exact (hre_lt hne).ne hEq
      rw [div_eq_iff hy.ne'] at hxy
      simpa using hxy
  · rintro rfl
    ring

/-- Splitting the logarithm of a product. A zero factor contributes nothing. -/
private theorem mul_log_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b) * log (a * b) = (a * b) * log a + (a * b) * log b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [log_zero]
  rcases hb.eq_or_lt with rfl | hb
  · simp [log_zero]
  · rw [log_mul ha.ne' hb.ne']
    ring

/-- **The entropy of a product table is the sum of the two entropies.**
Both lists are nonnegative and add up to one. -/
theorem shannon_mul (k : ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hA : ∑ i, a i = 1) (hB : ∑ j, b j = 1) :
    shannon k (fun t : ι × κ => a t.1 * b t.2) = shannon k a + shannon k b := by
  unfold shannon
  have hsplit : ∀ i j,
      (a i * b j) * log (a i * b j) =
        (a i * b j) * log (a i) + (a i * b j) * log (b j) :=
    fun i j => mul_log_add (ha i) (hb j)
  have hsum : ∑ t : ι × κ, (a t.1 * b t.2) * log (a t.1 * b t.2) =
      ∑ i, a i * log (a i) + ∑ j, b j * log (b j) := by
    simp_rw [hsplit, Fintype.sum_prod_type, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hB, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hA, one_mul]
  rw [hsum]
  ring

/-- One cell of a joint table, compared with the product of its marginals.
`y = 0` forces `x = 0`. -/
private theorem cell_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hzero : y = 0 → x = 0) : x * log y ≤ x * log x + y - x := by
  rcases hy.eq_or_lt with rfl | hy
  · have hx0 : x = 0 := hzero rfl
    simp [hx0, log_zero]
  · exact mul_log_le hx hy

private theorem cell_log_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hzero : y = 0 → x = 0) : x * log y = x * log x + y - x ↔ x = y := by
  rcases hy.eq_or_lt with rfl | hy
  · have hx0 : x = 0 := hzero rfl
    simp [hx0, log_zero]
  · exact mul_log_eq_iff hx hy

/-- `∑ x log x` on the row and column sums is at most the joint sum. The two
sums agree exactly when every cell is the product of its marginals. -/
private theorem marginal_log_spec (p : ι × κ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t = 1) :
    (∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
        ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) ≤
      ∑ t, p t * log (p t) ∧
    ((∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
        ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) =
      ∑ t, p t * log (p t) ↔
      ∀ i j, p (i, j) =
        (∑ j' : κ, p (i, j')) * (∑ i' : ι, p (i', j))) := by
  let pA : ι → ℝ := fun i => ∑ j, p (i, j)
  let pB : κ → ℝ := fun j => ∑ i, p (i, j)
  have hA : ∀ i, 0 ≤ pA i := fun i => Finset.sum_nonneg fun j _ => hp (i, j)
  have hB : ∀ j, 0 ≤ pB j := fun j => Finset.sum_nonneg fun i _ => hp (i, j)
  have hAsum : ∑ i, pA i = 1 := by
    simpa [pA, Fintype.sum_prod_type] using hsum
  have hBsum : ∑ j, pB j = 1 := by
    rw [← hsum, Fintype.sum_prod_type_right]
  have hprod : ∑ t : ι × κ, pA t.1 * pB t.2 = 1 := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hAsum, hBsum, mul_one]
  have hleA : ∀ i j, p (i, j) ≤ pA i := fun i j =>
    Finset.single_le_sum (fun j _ => hp (i, j)) (Finset.mem_univ j)
  have hleB : ∀ i j, p (i, j) ≤ pB j := fun i j =>
    Finset.single_le_sum (fun i _ => hp (i, j)) (Finset.mem_univ i)
  have hzero : ∀ i j, pA i * pB j = 0 → p (i, j) = 0 := by
    intro i j hy
    rcases mul_eq_zero.mp hy with hAi | hBj
    · exact le_antisymm (by simpa [hAi] using hleA i j) (hp (i, j))
    · exact le_antisymm (by simpa [hBj] using hleB i j) (hp (i, j))
  have hcell : ∀ i j, p (i, j) * log (pA i * pB j) ≤
      p (i, j) * log (p (i, j)) + pA i * pB j - p (i, j) := by
    intro i j
    exact cell_log_le (hp (i, j)) (mul_nonneg (hA i) (hB j)) (hzero i j)
  have hsplit : ∀ i j, p (i, j) * log (pA i * pB j) =
      p (i, j) * log (pA i) + p (i, j) * log (pB j) := by
    intro i j
    rcases (hp (i, j)).eq_or_lt with hp0 | hp0
    · rw [← hp0]
      simp
    · have hAi : 0 < pA i := lt_of_lt_of_le hp0 (hleA i j)
      have hBj : 0 < pB j := lt_of_lt_of_le hp0 (hleB i j)
      rw [log_mul hAi.ne' hBj.ne']
      ring
  have hsplit' : ∀ t : ι × κ, p t * log (pA t.1 * pB t.2) =
      p t * log (pA t.1) + p t * log (pB t.2) := fun t => hsplit t.1 t.2
  have hcancel : ∑ t : ι × κ, (p t * log (p t) + pA t.1 * pB t.2 - p t) =
      ∑ t, p t * log (p t) := by
    have hsplitSum : ∑ t, (p t * log (p t) + pA t.1 * pB t.2 - p t) =
        ∑ t, p t * log (p t) + ∑ t, (pA t.1 * pB t.2 - p t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hsplitSum, Finset.sum_sub_distrib, hprod, hsum, sub_self, add_zero]
  have hleft : ∑ t : ι × κ, p t * log (pA t.1 * pB t.2) ≤
      ∑ t, p t * log (p t) := by
    calc
      ∑ t, p t * log (pA t.1 * pB t.2) ≤
          ∑ t, (p t * log (p t) + pA t.1 * pB t.2 - p t) :=
        Finset.sum_le_sum fun t _ => hcell t.1 t.2
      _ = ∑ t, p t * log (p t) := hcancel
  have hmarg : ∑ t : ι × κ, p t * log (pA t.1 * pB t.2) =
      ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) := by
    simp_rw [hsplit', Fintype.sum_prod_type, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pA]
      rw [← Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pB]
      rw [← Finset.sum_mul]
  have hineq : ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) ≤
      ∑ t, p t * log (p t) := by
    rw [← hmarg]
    exact hleft
  refine ⟨by simpa only [pA, pB] using hineq, ?_⟩
  constructor
  · intro hEq
    have hsums : ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) =
        ∑ t, p t * log (p t) := by simpa only [pA, pB] using hEq
    have hgap0 : ∀ t : ι × κ, 0 ≤
        (p t * log (p t) + pA t.1 * pB t.2 - p t) -
          p t * log (pA t.1 * pB t.2) := by
      intro t
      linarith [hcell t.1 t.2]
    have hgapSum : ∑ t, ((p t * log (p t) + pA t.1 * pB t.2 - p t) -
        p t * log (pA t.1 * pB t.2)) = 0 := by
      rw [Finset.sum_sub_distrib, hcancel, hmarg, hsums, sub_self]
    intro i j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hgap0 t)).mp
      hgapSum (i, j) (Finset.mem_univ _)
    have hcellEq : p (i, j) * log (pA i * pB j) =
        p (i, j) * log (p (i, j)) + pA i * pB j - p (i, j) := by linarith
    have hxy :=
      (cell_log_eq_iff (hp (i, j)) (mul_nonneg (hA i) (hB j)) (hzero i j)).mp
        hcellEq
    simpa only [pA, pB] using hxy
  · intro hprodCell
    have hpEq : ∀ t : ι × κ, p t = pA t.1 * pB t.2 := by
      intro t
      simpa only [pA, pB] using hprodCell t.1 t.2
    have hsame : ∑ t, p t * log (p t) =
        ∑ t, p t * log (pA t.1 * pB t.2) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hpEq t]
    have hback : ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) =
        ∑ t, p t * log (p t) := by rw [hsame, hmarg]
    simpa only [pA, pB] using hback

/-- **Subadditivity of the Shannon entropy.** For a joint table with nonnegative
entries that add up to one, the entropy is at most the sum of the entropies of
the row sums and the column sums. `k` is positive. -/
theorem shannon_subadd (k : ℝ) (hk : 0 < k) (p : ι × κ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t = 1) :
    shannon k p ≤
      shannon k (fun i => ∑ j, p (i, j)) +
        shannon k (fun j => ∑ i, p (i, j)) := by
  have hineq := (marginal_log_spec p hp hsum).1
  have hneg : -k ≤ 0 := neg_nonpos.mpr hk.le
  unfold shannon
  calc
    -k * ∑ t, p t * log (p t) ≤
        -k * (∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
          ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) :=
      mul_le_mul_of_nonpos_left hineq hneg
    _ = -k * ∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
          -k * ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j)) := by ring

/-- **Equality in classical subadditivity.** The entropies agree exactly when
the joint table is the product of its row sums and its column sums. `k` is
positive. -/
theorem shannon_subadd_eq_iff (k : ℝ) (hk : 0 < k) (p : ι × κ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t = 1) :
    shannon k p =
      shannon k (fun i => ∑ j, p (i, j)) +
        shannon k (fun j => ∑ i, p (i, j)) ↔
      ∀ i j, p (i, j) =
        (∑ j' : κ, p (i, j')) * (∑ i' : ι, p (i', j)) := by
  have hiff := (marginal_log_spec p hp hsum).2
  have hk0 : -k ≠ 0 := neg_ne_zero.mpr hk.ne'
  unfold shannon
  constructor
  · intro hEq
    have hscaled : -k * ∑ t, p t * log (p t) =
        -k * (∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
          ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) := by
      rw [hEq]
      ring
    exact hiff.mp (mul_left_cancel₀ hk0 hscaled).symm
  · intro hprod
    rw [← hiff.mpr hprod]
    ring

end Subadditivity

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A diagonal entry of a Hermitian matrix is a real number. -/
private theorem hermitian_diag_coe {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (i : n) :
    ρ i i = RCLike.ofReal ((ρ i i).re) := by
  have hstar : star (ρ i i) = ρ i i := hρ.apply i i
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hstar
  exact Complex.ext rfl hstar

/-- One entry of `ρ`, written in its eigenbasis. -/
private theorem eigen_entry {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (i j : n) :
    ρ i j = ∑ a, (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i a *
      RCLike.ofReal (hρ.isHermitian.eigenvalues a) *
      star ((hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) j a) := by
  have hmat : ρ =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hρ.isHermitian.spectral_theorem
  refine (congr_fun (congr_fun hmat i) j).trans ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply]

/-- The real diagonal is the eigenbasis average of the eigenvalues. -/
private theorem diag_re_of_eigen {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (i : n) :
    (ρ i i).re = ∑ a, hρ.isHermitian.eigenvalues a *
      Complex.normSq ((hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i a) := by
  rw [eigen_entry hρ i i, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set z : ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i a
  set r : ℝ := hρ.isHermitian.eigenvalues a
  have hz : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hmul : z * RCLike.ofReal r * star z =
      RCLike.ofReal (r * Complex.normSq z) := by
    rw [show z * RCLike.ofReal r * star z = RCLike.ofReal r * (z * star z) by ring, hz]
    exact (Complex.ofReal_mul r (Complex.normSq z)).symm
  rw [hmul]
  rfl

private theorem unitary_row_normSq (U : Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ a, Complex.normSq ((U : Matrix n n ℂ) i a) = 1 := by
  have hmat : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hentry : ∑ a, (U : Matrix n n ℂ) i a * star ((U : Matrix n n ℂ) i a) = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hmat i) i
  simp_rw [Complex.star_def, Complex.mul_conj] at hentry
  simpa using congrArg Complex.re hentry

private theorem unitary_col_normSq (U : Matrix.unitaryGroup n ℂ) (a : n) :
    ∑ i, Complex.normSq ((U : Matrix n n ℂ) i a) = 1 := by
  have hmat : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hentry : ∑ i, star ((U : Matrix n n ℂ) i a) * (U : Matrix n n ℂ) i a = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hmat a) a
  simp_rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at hentry
  simpa using congrArg Complex.re hentry

/-- Jensen's inequality for `x log x` and a probability weight. -/
private theorem mul_log_jensen {ι : Type*} [Fintype ι] (w lam : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a, w a = 1) :
    (∑ a, w a * lam a) * log (∑ a, w a * lam a) ≤
      ∑ a, w a * (lam a * log (lam a)) := by
  simpa [smul_eq_mul] using convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w)
    (p := lam) (fun a _ => hw a) hsum (fun a _ => Set.mem_Ici.mpr (hlam a))

/-- Equality holds exactly on the eigenvalues that carry positive weight. -/
private theorem mul_log_jensen_eq {ι : Type*} [Fintype ι] (w lam : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a, w a = 1)
    (heq : (∑ a, w a * lam a) * log (∑ a, w a * lam a) =
      ∑ a, w a * (lam a * log (lam a)))
    ⦃a : ι⦄ (ha : w a ≠ 0) ⦃b : ι⦄ (hb : w b ≠ 0) : lam a = lam b := by
  have hiff := strictConvexOn_mul_log.map_sum_eq_iff_of_nonneg (t := Finset.univ)
    (w := w) (p := lam) (fun a _ => hw a) hsum
    (fun a _ => Set.mem_Ici.mpr (hlam a))
  have hsmul : (∑ a, w a • lam a) * log (∑ a, w a • lam a) =
      ∑ a, w a • (lam a * log (lam a)) := by simpa [smul_eq_mul] using heq
  exact hiff.mp hsmul (j := a) (Finset.mem_univ a) ha (k := b)
    (Finset.mem_univ b) hb

/-- A diagonal positive matrix has the same Shannon data on its diagonal and
on its eigenvalues. -/
private theorem shannon_eigen_eq_diag (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hdiag : ρ = diagonal fun i => ρ i i) :
    shannon k hρ.isHermitian.eigenvalues = shannon k (fun i => (ρ i i).re) := by
  have hcoe : ∀ i, ρ i i = RCLike.ofReal ((ρ i i).re) :=
    fun i => hermitian_diag_coe hρ.isHermitian i
  have hroots : ρ.charpoly.roots = Finset.univ.val.map fun i => ρ i i := by
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hm : Finset.univ.val.map (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) =
      Finset.univ.val.map fun i => ρ i i := by
    rw [← hρ.isHermitian.roots_charpoly_eq_eigenvalues, hroots]
  have hidx : Finset.univ.val.map (fun i => ρ i i) =
      Finset.univ.val.map (RCLike.ofReal ∘ fun i => (ρ i i).re) :=
    Multiset.map_congr rfl fun i _ => hcoe i
  have hm' := hm.trans hidx
  have hmR : Finset.univ.val.map hρ.isHermitian.eigenvalues =
      Finset.univ.val.map fun i => (ρ i i).re := by
    apply_fun Multiset.map RCLike.re at hm'
    simpa [Function.comp_def, RCLike.ofReal_re] using hm'
  have hsum : (Finset.univ.val.map fun i => hρ.isHermitian.eigenvalues i *
        log (hρ.isHermitian.eigenvalues i)).sum =
      (Finset.univ.val.map fun i => (ρ i i).re * log ((ρ i i).re)).sum := by
    have hmap := congrArg (Multiset.map fun x : ℝ => x * log x) hmR
    simpa [Multiset.map_map, Function.comp_def] using congrArg Multiset.sum hmap
  have hfin : ∑ i, hρ.isHermitian.eigenvalues i * log (hρ.isHermitian.eigenvalues i) =
      ∑ i, (ρ i i).re * log ((ρ i i).re) := hsum
  unfold shannon
  rw [hfin]

/-- **The diagonal bound.** The von Neumann entropy is at most the Shannon
entropy of the diagonal entries. `k` is positive. Conjugating by a unitary
reads the diagonal in any orthonormal basis. -/
theorem vonNeumann_le_diag (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) :
    vonNeumann k ρ ≤ shannon k (fun i => (ρ i i).re) := by
  set u := hρ.isHermitian.eigenvectorUnitary
  set lam : n → ℝ := hρ.isHermitian.eigenvalues
  set d : n → ℝ := fun i => (ρ i i).re
  set w : n → n → ℝ := fun i a => Complex.normSq ((u : Matrix n n ℂ) i a)
  have hlam : ∀ a, 0 ≤ lam a := fun a => hρ.eigenvalues_nonneg a
  have hrow : ∀ i, ∑ a, w i a = 1 := fun i => unitary_row_normSq u i
  have hcol : ∀ a, ∑ i, w i a = 1 := fun a => unitary_col_normSq u a
  have hd : ∀ i, d i = ∑ a, w i a * lam a := by
    intro i
    dsimp only [d]
    rw [diag_re_of_eigen hρ i]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [w, lam, u]
    rw [mul_comm]
  have hrowLe : ∀ i, d i * log (d i) ≤ ∑ a, w i a * (lam a * log (lam a)) := by
    intro i
    rw [hd i]
    exact mul_log_jensen (w i) lam (fun a => Complex.normSq_nonneg _) hlam (hrow i)
  have hcollapse : ∑ i, ∑ a, w i a * (lam a * log (lam a)) =
      ∑ a, lam a * log (lam a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hcol a, one_mul]
  have hsumLe : ∑ i, d i * log (d i) ≤ ∑ a, lam a * log (lam a) := by
    calc
      ∑ i, d i * log (d i) ≤ ∑ i, ∑ a, w i a * (lam a * log (lam a)) :=
        Finset.sum_le_sum fun i _ => hrowLe i
      _ = ∑ a, lam a * log (lam a) := hcollapse
  have hneg : -k ≤ 0 := neg_nonpos.mpr hk.le
  rw [vonNeumann_eq_shannon k hρ]
  unfold shannon
  calc
    -k * ∑ a, lam a * log (lam a) ≤ -k * ∑ i, d i * log (d i) :=
      mul_le_mul_of_nonpos_left hsumLe hneg
    _ = -k * ∑ i, (ρ i i).re * log ((ρ i i).re) := by simp [d]

/-- **Equality in the diagonal bound.** The entropies agree exactly when `ρ`
is diagonal. `k` is positive. -/
theorem vonNeumann_eq_diag_iff (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) :
    vonNeumann k ρ = shannon k (fun i => (ρ i i).re) ↔
      ρ = diagonal (fun i => ρ i i) := by
  constructor
  · intro hS
    set u := hρ.isHermitian.eigenvectorUnitary
    set U : Matrix n n ℂ := (u : Matrix n n ℂ)
    set lam : n → ℝ := hρ.isHermitian.eigenvalues
    set d : n → ℝ := fun i => (ρ i i).re
    set w : n → n → ℝ := fun i a => Complex.normSq (U i a)
    have hlam : ∀ a, 0 ≤ lam a := fun a => hρ.eigenvalues_nonneg a
    have hrow : ∀ i, ∑ a, w i a = 1 := fun i => unitary_row_normSq u i
    have hcol : ∀ a, ∑ i, w i a = 1 := fun a => unitary_col_normSq u a
    have hd : ∀ i, d i = ∑ a, w i a * lam a := by
      intro i
      dsimp only [d]
      rw [diag_re_of_eigen hρ i]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [w, lam, U, u]
      rw [mul_comm]
    have hsums : ∑ i, d i * log (d i) = ∑ a, lam a * log (lam a) := by
      have hent : shannon k lam = shannon k d := by
        rw [← vonNeumann_eq_shannon k hρ, hS]
      unfold shannon at hent
      exact (mul_left_cancel₀ (neg_ne_zero.mpr hk.ne') hent).symm
    have hcollapse : ∑ i, ∑ a, w i a * (lam a * log (lam a)) =
        ∑ a, lam a * log (lam a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hcol a, one_mul]
    have hrowLe : ∀ i, d i * log (d i) ≤
        ∑ a, w i a * (lam a * log (lam a)) := by
      intro i
      rw [hd i]
      exact mul_log_jensen (w i) lam (fun a => Complex.normSq_nonneg _) hlam
        (hrow i)
    have hgap0 : ∀ i, 0 ≤ ∑ a, w i a * (lam a * log (lam a)) - d i * log (d i) :=
      fun i => sub_nonneg.mpr (hrowLe i)
    have hgapSum : ∑ i, (∑ a, w i a * (lam a * log (lam a)) -
        d i * log (d i)) = 0 := by
      rw [Finset.sum_sub_distrib, hcollapse, hsums, sub_self]
    have hzero : ∀ i, ∑ a, w i a * (lam a * log (lam a)) = d i * log (d i) := by
      intro i
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hgap0 i)).mp
        hgapSum i (Finset.mem_univ _)
      linarith
    have hconst : ∀ i a, w i a ≠ 0 → lam a = d i := by
      intro i a ha
      obtain ⟨b, hb⟩ : ∃ b, w i b ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hzeroW : ∑ c, w i c = 0 := Finset.sum_eq_zero fun c _ => hnone c
        exact one_ne_zero ((hrow i).symm.trans hzeroW)
      have hsame : lam a = lam b := mul_log_jensen_eq (w i) lam
        (fun c => Complex.normSq_nonneg _) hlam (hrow i)
        (by rw [← hd i]; exact (hzero i).symm) ha hb
      have hdval : d i = lam b := by
        rw [hd i]
        have hreplace : ∑ c, w i c * lam c = ∑ c, w i c * lam b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rcases eq_or_ne (w i c) 0 with hc | hc
          · simp [hc]
          · rw [mul_log_jensen_eq (w i) lam (fun t => Complex.normSq_nonneg _)
              hlam (hrow i) (by rw [← hd i]; exact (hzero i).symm) hc hb]
        rw [hreplace, ← Finset.sum_mul, hrow i, one_mul]
      rw [hsame, hdval]
    have hcoe : ∀ i, ρ i i = RCLike.ofReal (d i) := by
      intro i
      simpa [d] using hermitian_diag_coe hρ.isHermitian i
    ext i j
    have hunit : ∑ a, U i a * star (U j a) = (1 : Matrix n n ℂ) i j := by
      have hmat : U * star U = 1 := Unitary.coe_mul_star_self u
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
        congr_fun (congr_fun hmat i) j
    have hterm : ∀ a, U i a * RCLike.ofReal (lam a) * star (U j a) =
        RCLike.ofReal (d i) * (U i a * star (U j a)) := by
      intro a
      rcases eq_or_ne (w i a) 0 with ha | ha
      · have hU0 : U i a = 0 := (Complex.normSq_eq_zero).mp (by simpa [w] using ha)
        simp [hU0]
      · rw [hconst i a (by simpa [w] using ha)]
        ring
    have hρij : ρ i j = ∑ a, U i a * RCLike.ofReal (lam a) * star (U j a) := by
      simpa only [U, u, lam] using eigen_entry hρ i j
    have hentry : ρ i j = RCLike.ofReal (d i) * (1 : Matrix n n ℂ) i j := by
      rw [hρij]
      refine (Finset.sum_congr rfl fun a _ => hterm a).trans ?_
      rw [← Finset.mul_sum, hunit]
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
      exact (hcoe i).symm
    · calc
        RCLike.ofReal (d i) * (1 : Matrix n n ℂ) i j
            = RCLike.ofReal (d i) * 0 :=
          congrArg (fun z => RCLike.ofReal (d i) * z) (Matrix.one_apply_ne hij)
        _ = 0 := mul_zero _
        _ = (diagonal fun k => ρ k k) i j :=
          (Matrix.diagonal_apply_ne (fun k => ρ k k) hij).symm
  · intro hdiag
    rw [vonNeumann_eq_shannon k hρ, shannon_eigen_eq_diag k hρ hdiag]

/-- **The diagonal bound in a chosen basis.** The columns of `U` are the
orthonormal basis. `k` is positive. -/
theorem vonNeumann_le_diag_basis (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    vonNeumann k ρ ≤ shannon k (fun i =>
      ((star (U : Matrix n n ℂ) * ρ * U) i i).re) := by
  set σ : Matrix n n ℂ := star (U : Matrix n n ℂ) * ρ * U
  have hUnit : IsUnit (star (U : Matrix n n ℂ)) := (Unitary.toUnits (star U)).isUnit
  have hσ : σ.PosSemidef := by
    simpa [σ, Unitary.coe_star, star_star] using
      (hUnit.posSemidef_star_right_conjugate_iff.mpr hρ :
        (star (U : Matrix n n ℂ) * ρ * star (star (U : Matrix n n ℂ))).PosSemidef)
  have hS : vonNeumann k σ = vonNeumann k ρ := by
    simpa [σ, Unitary.coe_star, star_star] using vonNeumann_unitary k hρ (star U)
  calc
    vonNeumann k ρ = vonNeumann k σ := hS.symm
    _ ≤ shannon k (fun i => (σ i i).re) := vonNeumann_le_diag k hk hσ
    _ = shannon k (fun i => ((star (U : Matrix n n ℂ) * ρ * U) i i).re) := by
      simp [σ]

/-- **Equality in a chosen basis.** The bound is an equality exactly when `ρ`
is diagonal in the basis given by the columns of `U`. -/
theorem vonNeumann_eq_diag_basis_iff (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    vonNeumann k ρ = shannon k (fun i =>
      ((star (U : Matrix n n ℂ) * ρ * U) i i).re) ↔
      star (U : Matrix n n ℂ) * ρ * U =
        diagonal (fun i => (star (U : Matrix n n ℂ) * ρ * U) i i) := by
  set σ : Matrix n n ℂ := star (U : Matrix n n ℂ) * ρ * U
  have hUnit : IsUnit (star (U : Matrix n n ℂ)) := (Unitary.toUnits (star U)).isUnit
  have hσ : σ.PosSemidef := by
    simpa [σ, Unitary.coe_star, star_star] using
      (hUnit.posSemidef_star_right_conjugate_iff.mpr hρ :
        (star (U : Matrix n n ℂ) * ρ * star (star (U : Matrix n n ℂ))).PosSemidef)
  have hS : vonNeumann k σ = vonNeumann k ρ := by
    simpa [σ, Unitary.coe_star, star_star] using vonNeumann_unitary k hρ (star U)
  rw [← hS]
  simpa [σ] using vonNeumann_eq_diag_iff k hk hσ

end Diagonal

section Quantum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open FromAxioms.Composite
open scoped Kronecker

/-- The eigenvalues of a positive matrix sum to the real part of its trace. -/
private theorem eigenvalue_sum {p : Type*} [Fintype p] [DecidableEq p]
    {α : Matrix p p ℂ} (hα : α.PosSemidef) :
    ∑ i, hα.isHermitian.eigenvalues i = (α.trace).re := by
  set U : Matrix p p ℂ := (hα.isHermitian.eigenvectorUnitary : Matrix p p ℂ)
  set lam : p → ℝ := hα.isHermitian.eigenvalues
  have hU : star U * U = 1 :=
    Unitary.coe_star_mul_self hα.isHermitian.eigenvectorUnitary
  have hspec : α = U * diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hα.isHermitian.spectral_theorem
  rw [hspec, Matrix.trace_mul_cycle, hU, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rfl

/-- Subadditivity for a state on a product, together with the equality case.
`ρA = ptraceB ρ` is Alice's reduced state and `ρB = ptraceA ρ` is Bob's. -/
private theorem vonNeumann_subadd_spec (k : ℝ) (hk : 0 < k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumann k ρ ≤ vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) ∧
      (vonNeumann k ρ = vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) ↔
        ρ = ptraceB ρ ⊗ₖ ptraceA ρ) := by
  set ρA : Matrix m m ℂ := ptraceB ρ
  set ρB : Matrix n n ℂ := ptraceA ρ
  have hA : ρA.PosSemidef := ptraceB_posSemidef hρ
  have hB : ρB.PosSemidef := ptraceA_posSemidef hρ
  set UA := hA.isHermitian.eigenvectorUnitary
  set UB := hB.isHermitian.eigenvectorUnitary
  set MA : Matrix m m ℂ := (UA : Matrix m m ℂ)
  set MB : Matrix n n ℂ := (UB : Matrix n n ℂ)
  set lamA : m → ℝ := hA.isHermitian.eigenvalues
  set lamB : n → ℝ := hB.isHermitian.eigenvalues
  set DA : Matrix m m ℂ := diagonal (RCLike.ofReal ∘ lamA)
  set DB : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ lamB)
  set V : Matrix (m × n) (m × n) ℂ := MA ⊗ₖ MB
  set σ : Matrix (m × n) (m × n) ℂ := star V * ρ * V
  have hMA : MA * star MA = 1 := Unitary.coe_mul_star_self UA
  have hMA' : star MA * MA = 1 := Unitary.coe_star_mul_self UA
  have hMB : MB * star MB = 1 := Unitary.coe_mul_star_self UB
  have hMB' : star MB * MB = 1 := Unitary.coe_star_mul_self UB
  have hstarV : star V = star MA ⊗ₖ star MB := by
    dsimp only [V]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
  have hVmul : V * star V = 1 := by
    rw [hstarV]
    dsimp only [V]
    rw [← Matrix.mul_kronecker_mul, hMA, hMB, Matrix.one_kronecker_one]
  have hVmul' : star V * V = 1 := by
    rw [hstarV]
    dsimp only [V]
    rw [← Matrix.mul_kronecker_mul, hMA', hMB', Matrix.one_kronecker_one]
  let W : Matrix.unitaryGroup (m × n) ℂ := ⟨V, hVmul', hVmul⟩
  have hUnit : IsUnit (W : Matrix (m × n) (m × n) ℂ) := Unitary.isUnit_coe
  have hσ : σ.PosSemidef := by
    simpa [σ, W] using
      (hUnit.posSemidef_star_left_conjugate_iff.mpr hρ :
        (star (W : Matrix (m × n) (m × n) ℂ) * ρ * W).PosSemidef)
  have hS : vonNeumann k σ = vonNeumann k ρ := by
    simpa [σ, W, Unitary.coe_star, star_star] using vonNeumann_unitary k hρ (star W)
  have hDA : star MA * ρA * MA = DA := by
    have hspec := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec
    simpa only [MA, ρA, lamA, DA] using hspec
  have hDB : star MB * ρB * MB = DB := by
    have hspec := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec
    simpa only [MB, ρB, lamB, DB] using hspec
  have hρA : ρA = MA * DA * star MA := by
    have hspec := hA.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [MA, ρA, lamA, DA] using hspec
  have hρB : ρB = MB * DB * star MB := by
    have hspec := hB.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [MB, ρB, lamB, DB] using hspec
  have hσA : ptraceB σ = star MA * ρA * MA := by
    dsimp only [σ, V, ρA]
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact ptraceB_conj MA MB hMB ρ
  have hσB : ptraceA σ = star MB * ρB * MB := by
    dsimp only [σ, V, ρB]
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact ptraceA_conj MA MB hMA ρ
  have hptrA : ptraceB σ = DA := hσA.trans hDA
  have hptrB : ptraceA σ = DB := hσB.trans hDB
  set d : m × n → ℝ := fun t => (σ t t).re
  have hsumσA : ∀ i, ∑ j, σ (i, j) (i, j) = RCLike.ofReal (lamA i) := by
    intro i
    have hpt : ptraceB σ i i = ∑ j, σ (i, j) (i, j) := ptraceB_apply _ _ _
    have hdi : DA i i = RCLike.ofReal (lamA i) := by
      dsimp only [DA]
      rw [Matrix.diagonal_apply_eq, Function.comp_apply]
    have hEq : ptraceB σ i i = DA i i := congr_fun (congr_fun hptrA i) i
    rw [← hpt, hEq, hdi]
  have hsumσB : ∀ j, ∑ i, σ (i, j) (i, j) = RCLike.ofReal (lamB j) := by
    intro j
    have hpt : ptraceA σ j j = ∑ i, σ (i, j) (i, j) := ptraceA_apply _ _ _
    have hdi : DB j j = RCLike.ofReal (lamB j) := by
      dsimp only [DB]
      rw [Matrix.diagonal_apply_eq, Function.comp_apply]
    have hEq : ptraceA σ j j = DB j j := congr_fun (congr_fun hptrB j) j
    rw [← hpt, hEq, hdi]
  have hmargA : ∀ i, ∑ j, d (i, j) = lamA i := by
    intro i
    have hre : ∑ j, d (i, j) = Complex.re (∑ j, σ (i, j) (i, j)) := by
      simp only [d, ← Complex.re_sum]
    rw [hre, hsumσA i, ← RCLike.re_eq_complex_re]
    exact RCLike.ofReal_re (lamA i)
  have hmargB : ∀ j, ∑ i, d (i, j) = lamB j := by
    intro j
    have hre : ∑ i, d (i, j) = Complex.re (∑ i, σ (i, j) (i, j)) := by
      simp only [d, ← Complex.re_sum]
    rw [hre, hsumσB j, ← RCLike.re_eq_complex_re]
    exact RCLike.ofReal_re (lamB j)
  have hd0 : ∀ t, 0 ≤ d t := by
    intro t
    exact (RCLike.nonneg_iff.mp (hσ.diag_nonneg (i := t))).1
  have htrσ : σ.trace = ρ.trace := by
    dsimp only [σ]
    rw [Matrix.trace_mul_cycle, hVmul, one_mul]
  have hdsum : ∑ t, d t = 1 := by
    calc
      ∑ t, d t = ∑ t, (σ t t).re := by simp [d]
      _ = (∑ t, σ t t).re := by rw [← Complex.re_sum]
      _ = (σ.trace).re := by simp [Matrix.trace, Matrix.diag_apply]
      _ = (ρ.trace).re := by rw [htrσ]
      _ = 1 := by rw [htr]; exact Complex.one_re
  have hsumLamA : ∑ i, lamA i = 1 := by
    have htrA : ρA.trace = 1 := by
      dsimp only [ρA]
      rw [ptraceB_trace, htr]
    dsimp only [lamA]
    rw [eigenvalue_sum hA, htrA]
    exact Complex.one_re
  have hsumLamB : ∑ j, lamB j = 1 := by
    have htrB : ρB.trace = 1 := by
      dsimp only [ρB]
      rw [ptraceA_trace, htr]
    dsimp only [lamB]
    rw [eigenvalue_sum hB, htrB]
    exact Complex.one_re
  have hdiagLe : vonNeumann k σ ≤ shannon k d := vonNeumann_le_diag k hk hσ
  have hSA : vonNeumann k ρA = shannon k lamA := by
    simpa [ρA, lamA] using vonNeumann_eq_shannon k hA
  have hSB : vonNeumann k ρB = shannon k lamB := by
    simpa [ρB, lamB] using vonNeumann_eq_shannon k hB
  have hclass : shannon k d ≤ shannon k lamA + shannon k lamB := by
    have hsub := shannon_subadd k hk d hd0 hdsum
    rw [funext hmargA, funext hmargB] at hsub
    exact hsub
  have hineq : vonNeumann k ρ ≤ vonNeumann k ρA + vonNeumann k ρB := by
    calc
      vonNeumann k ρ = vonNeumann k σ := hS.symm
      _ ≤ shannon k d := hdiagLe
      _ ≤ shannon k lamA + shannon k lamB := hclass
      _ = vonNeumann k ρA + vonNeumann k ρB := by rw [← hSA, ← hSB]
  refine ⟨by simpa [ρA, ρB] using hineq, ?_⟩
  constructor
  · intro hEq
    have htot : vonNeumann k σ = vonNeumann k ρA + vonNeumann k ρB := by
      rw [hS, hEq, hSA, hSB]
    have hBd : shannon k d = shannon k lamA + shannon k lamB := by
      apply le_antisymm hclass
      calc
        shannon k lamA + shannon k lamB =
            vonNeumann k ρA + vonNeumann k ρB := by rw [hSA, hSB]
        _ = vonNeumann k σ := htot.symm
        _ ≤ shannon k d := hdiagLe
    have hAd : vonNeumann k σ = shannon k d := by
      calc
        vonNeumann k σ = vonNeumann k ρA + vonNeumann k ρB := htot
        _ = shannon k lamA + shannon k lamB := by rw [hSA, hSB]
        _ = shannon k d := hBd.symm
    have hShannonEq : shannon k d =
        shannon k (fun i => ∑ j, d (i, j)) +
          shannon k (fun j => ∑ i, d (i, j)) := by
      rw [funext hmargA, funext hmargB]
      exact hBd
    have hcell : ∀ i j, d (i, j) = lamA i * lamB j := by
      intro i j
      rw [← hmargA i, ← hmargB j]
      exact (shannon_subadd_eq_iff k hk d hd0 hdsum).mp hShannonEq i j
    have hdiagσ : σ = diagonal fun t => σ t t :=
      (vonNeumann_eq_diag_iff k hk hσ).mp hAd
    have hσdiag : σ = diagonal fun t =>
        (RCLike.ofReal ∘ lamA) t.1 * (RCLike.ofReal ∘ lamB) t.2 := by
      rw [hdiagσ]
      ext t t'
      by_cases htt : t = t'
      · subst htt
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          hermitian_diag_coe hσ.isHermitian t]
        have hre : (σ t t).re = lamA t.1 * lamB t.2 := by
          have hc := hcell t.1 t.2
          simp only [d, Prod.mk.eta] at hc
          exact hc
        rw [hre, RCLike.ofReal_mul, Function.comp_apply, Function.comp_apply]
      · exact (Matrix.diagonal_apply_ne (fun s => σ s s) htt).trans
          (Matrix.diagonal_apply_ne _ htt).symm
    have hσeq : σ = DA ⊗ₖ DB := by
      rw [hσdiag, ← Matrix.diagonal_kronecker_diagonal]
    have hback : V * σ * star V = ρ := by
      dsimp only [σ]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVmul, one_mul, Matrix.mul_assoc,
        hVmul, mul_one]
    have hfactor : V * (DA ⊗ₖ DB) * (star MA ⊗ₖ star MB) = ρA ⊗ₖ ρB := by
      dsimp only [V]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hρA, ← hρB]
    calc
      ρ = V * σ * star V := hback.symm
      _ = V * (DA ⊗ₖ DB) * (star MA ⊗ₖ star MB) := by
        rw [hσeq, hstarV]
      _ = ρA ⊗ₖ ρB := hfactor
      _ = ptraceB ρ ⊗ₖ ptraceA ρ := by simp [ρA, ρB]
  · intro hfactor
    have hσprod : σ = DA ⊗ₖ DB := by
      have hcalc : star V * (ρA ⊗ₖ ρB) * V = DA ⊗ₖ DB := by
        rw [hstarV]
        dsimp only [V]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hDA, hDB]
      dsimp only [σ]
      rw [hfactor]
      exact hcalc
    have hposD : (DA ⊗ₖ DB).PosSemidef := by simpa [hσprod] using hσ
    have hself : DA ⊗ₖ DB = diagonal fun t => (DA ⊗ₖ DB) t t := by
      rw [Matrix.diagonal_kronecker_diagonal]
      ext t t'
      by_cases htt : t = t'
      · subst htt
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      · exact (Matrix.diagonal_apply_ne _ htt).trans
          (Matrix.diagonal_apply_ne _ htt).symm
    have hre : ∀ t, ((DA ⊗ₖ DB) t t).re = lamA t.1 * lamB t.2 := by
      intro t
      rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_apply_eq,
        Function.comp_apply, Function.comp_apply, ← RCLike.ofReal_mul]
      rfl
    have hlam0A : ∀ i, 0 ≤ lamA i := fun i => hA.eigenvalues_nonneg i
    have hlam0B : ∀ j, 0 ≤ lamB j := fun j => hB.eigenvalues_nonneg j
    calc
      vonNeumann k ρ = vonNeumann k σ := hS.symm
      _ = vonNeumann k (DA ⊗ₖ DB) := by rw [hσprod]
      _ = shannon k (fun t => ((DA ⊗ₖ DB) t t).re) := by
        rw [vonNeumann_eq_shannon k hposD, shannon_eigen_eq_diag k hposD hself]
      _ = shannon k (fun t : m × n => lamA t.1 * lamB t.2) := by
        rw [funext hre]
      _ = shannon k lamA + shannon k lamB := by
        exact shannon_mul (a := lamA) (b := lamB) k hlam0A hlam0B hsumLamA
          hsumLamB
      _ = vonNeumann k ρA + vonNeumann k ρB := by rw [hSA, hSB]
      _ = vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) := by simp [ρA, ρB]

/-- **Subadditivity of von Neumann entropy.** For a state on a finite product,
`S(ρ) ≤ S(ρA) + S(ρB)`. `ρA` is `ptraceB ρ` and `ρB` is `ptraceA ρ`. `k` is
positive. Zero eigenvalues are included. -/
theorem vonNeumann_subadd (k : ℝ) (hk : 0 < k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumann k ρ ≤ vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) :=
  (vonNeumann_subadd_spec k hk hρ htr).1

/-- **Equality in subadditivity.** The gap vanishes exactly when the state is
the product of its reduced states. `k` is positive. -/
theorem vonNeumann_subadd_eq_iff (k : ℝ) (hk : 0 < k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumann k ρ = vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) ↔
      ρ = ptraceB ρ ⊗ₖ ptraceA ρ :=
  (vonNeumann_subadd_spec k hk hρ htr).2

/-- `star v ⬝ᵥ v = 2` for the unnormalized singlet vector. -/
private theorem singletVec_normSq : star Locc.singletVec ⬝ᵥ Locc.singletVec = 2 := by
  have h00 : (star Locc.singletVec) (0, 0) * Locc.singletVec (0, 0) = 0 := by
    simp [Pi.star_apply, Locc.singletVec_00, star_zero, mul_zero]
  have h01 : (star Locc.singletVec) (0, 1) * Locc.singletVec (0, 1) = 1 := by
    simp [Pi.star_apply, Locc.singletVec_01, star_one, mul_one]
  have h10 : (star Locc.singletVec) (1, 0) * Locc.singletVec (1, 0) = 1 := by
    simp [Pi.star_apply, Locc.singletVec_10, star_neg, star_one, mul_one]
  have h11 : (star Locc.singletVec) (1, 1) * Locc.singletVec (1, 1) = 0 := by
    simp [Pi.star_apply, Locc.singletVec_11, star_zero, mul_zero]
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    h00, h01, Fin.sum_univ_two, h10, h11]
  norm_num

/-- The singlet is the projector onto `01 - 10`. -/
private theorem singlet_idem : Locc.singlet * Locc.singlet = Locc.singlet := by
  set v : Fin 2 × Fin 2 → ℂ := Locc.singletVec
  set c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hP : Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
      (2 : ℂ) • Matrix.vecMulVec v (star v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, singletVec_normSq, Matrix.vecMulVec_smul]
  have hc : c * c * 2 = c := by norm_num [c]
  unfold Locc.singlet
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, smul_smul, hc]

/-- Half the identity on one qubit has entropy `k log 2`. -/
private theorem half_id_entropy (k : ℝ) :
    vonNeumann k (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = k * log 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
  have hM : M.PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num))
  have hform : M = diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [M]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr
    funext i
    simp [Pi.smul_apply]
  have hpos : (diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)).PosSemidef := by
    rw [← hform]
    exact hM
  have hself : diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) =
      diagonal fun i => (diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ))) i i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · exact (Matrix.diagonal_apply_ne _ hij).trans
        (Matrix.diagonal_apply_ne _ hij).symm
  rw [hform, vonNeumann_eq_shannon k hpos, shannon_eigen_eq_diag k hpos hself]
  have hre : ∀ i, ((diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) i i).re =
      1 / (Fintype.card (Fin 2) : ℝ) := by
    intro i
    rw [Matrix.diagonal_apply_eq, Fintype.card_fin]
    rfl
  rw [funext hre]
  exact uniform_entropy k (by simp [Fintype.card_fin])

private theorem singlet_ptraceA_half :
    ptraceA Locc.singlet = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext j j'
  simp only [ptraceA_apply, Locc.singlet_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases j <;> fin_cases j' <;>
    simp [Locc.singletVec_00, Locc.singletVec_01, Locc.singletVec_10, Locc.singletVec_11,
      star_zero, star_one, star_neg]

private theorem singlet_ptraceB_half :
    ptraceB Locc.singlet = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i i'
  simp only [ptraceB_apply, Locc.singlet_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases i' <;>
    simp [Locc.singletVec_00, Locc.singletVec_01, Locc.singletVec_10, Locc.singletVec_11,
      star_zero, star_one, star_neg]

/-- **The singlet has entropy zero.** It is the projector on `01 - 10`, so its
eigenvalues are `0` and `1`, and both give `λ log λ = 0`. -/
theorem singlet_entropy (k : ℝ) : vonNeumann k Locc.singlet = 0 := by
  have hρ : Locc.singlet.PosSemidef := Locc.singlet_posSemidef
  have hsub : spectrum ℂ Locc.singlet ⊆ {(0 : ℂ), 1} :=
    IsIdempotentElem.spectrum_subset ℂ singlet_idem
  rw [vonNeumann_eq_shannon k hρ]
  have hzero : ∀ i, hρ.isHermitian.eigenvalues i *
      log (hρ.isHermitian.eigenvalues i) = 0 := by
    intro i
    have hmem : (hρ.isHermitian.eigenvalues i : ℂ) ∈ spectrum ℂ Locc.singlet := by
      rw [hρ.isHermitian.spectrum_eq_image_range]
      exact ⟨hρ.isHermitian.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    have h01 : (hρ.isHermitian.eigenvalues i : ℂ) = 0 ∨
        (hρ.isHermitian.eigenvalues i : ℂ) = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hsub hmem
    rcases h01 with h | h
    · have h0 : hρ.isHermitian.eigenvalues i = 0 := congrArg RCLike.re h
      rw [h0, zero_mul]
    · have h1 : hρ.isHermitian.eigenvalues i = 1 := by
        have hr := congrArg Complex.re h
        rw [Complex.ofReal_re, Complex.one_re] at hr
        exact hr
      rw [h1, log_one, mul_zero]
  unfold shannon
  rw [Finset.sum_congr rfl (fun i _ => hzero i), Finset.sum_const_zero, mul_zero]

/-- **Each half of the singlet has entropy `k log 2`.** Both reduced states are
half the identity on one qubit. -/
theorem singlet_reduced_entropy (k : ℝ) :
    vonNeumann k (ptraceB Locc.singlet) = k * log 2 ∧
      vonNeumann k (ptraceA Locc.singlet) = k * log 2 := by
  constructor
  · rw [singlet_ptraceB_half]
    exact half_id_entropy k
  · rw [singlet_ptraceA_half]
    exact half_id_entropy k

end Quantum

end FromAxioms.Shannon
