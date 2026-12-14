import Mathlib
import FromAxioms.Capacity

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

/-- **The entropy of a state is the Shannon entropy of its odds.** -/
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

end FromAxioms.Shannon
