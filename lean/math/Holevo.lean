import math.QuantumChannels
import math.EntropyContinuity
import math.Fano

/-!
# Information available from a finite quantum ensemble

Average the relative entropy to the mean state. A term of positive weight
always satisfies the support requirement. A term of zero weight contributes
nothing, so no product of zero with infinity is needed. Data processing
makes the resulting Holevo quantity decrease under a channel.
-/

namespace Theory.Holevo

open Matrix Real Shannon RelativeEntropy QuantumChannels
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {X Y n m ι : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
  {p : X → ℝ} {ρ : X → Matrix n n ℂ} {K : ι → Matrix m n ℂ}

def average (p : X → ℝ) (ρ : X → Matrix n n ℂ) := ∑ i, p i • ρ i

/-- The Holevo quantity in nats. -/
def chi (p : X → ℝ) (ρ : X → Matrix n n ℂ) :=
  vonNeumann 1 (average p ρ) - ∑ i, p i * vonNeumann 1 (ρ i)

omit [DecidableEq n] [Fintype n] in
theorem average_pos (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, (ρ i).PosSemidef) :
    (average p ρ).PosSemidef :=
  posSemidef_sum _ fun i _ => (hρ i).smul (hp i)

omit [DecidableEq n] in
theorem average_trace (ha : ∑ i, p i = 1) (ht : ∀ i, (ρ i).trace = 1) :
    (average p ρ).trace = 1 := by
  simp only [average, trace_sum, trace_smul, ht, Complex.real_smul, mul_one,
    ← Complex.ofReal_sum, ha, Complex.ofReal_one]

omit [DecidableEq n] in
theorem average_test (p : X → ℝ) (ρ : X → Matrix n n ℂ) (E : Matrix n n ℂ) :
    (average p ρ * E).trace.re = ∑ i, p i * (ρ i * E).trace.re := by
  simp only [average, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]

theorem support_average (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, (ρ i).PosSemidef)
    {i : X} (hi : p i ≠ 0) : Supported (ρ i) (average p ρ) := by
  intro E he hz
  rw [average_test] at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (hp j) (Capacity.trace_mul_posSemidef_nonneg _ E (hρ j) he).1)).mp hz i
      (Finset.mem_univ _)
  exact (mul_eq_zero.mp h).resolve_left hi

private theorem chi_formula (p : X → ℝ) (ρ : X → Matrix n n ℂ) :
    chi p ρ = ∑ i, p i * (ρ i * (cfc log (ρ i) - cfc log (average p ρ))).trace.re := by
  unfold chi vonNeumann
  rw [average_test]
  simp only [trace_sub, Complex.sub_re, mul_sub, Finset.sum_sub_distrib,
    neg_mul, one_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Positive-weight terms have finite relative entropy. The value of
`toReal` in a zero-weight term is immaterial. -/
theorem chi_relative (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, (ρ i).PosSemidef) :
    chi p ρ = ∑ i, p i * (relativeEntropy (ρ i) (average p ρ)).toReal := by
  rw [chi_formula]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = 0
  · simp [h]
  rw [of_support (support_average hp hρ h),EReal.toReal_coe]

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
theorem evolve_average (K : ι → Matrix m n ℂ) (p : X → ℝ) (ρ : X → Matrix n n ℂ) :
    average p (fun i => evolve K (ρ i)) = evolve K (average p ρ) := by
  simp only [average, evolve, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

theorem chi_evolve_le (hk : ∑ i, (K i)ᴴ * K i = 1) (hp : ∀ i, 0 ≤ p i)
    (hρ : ∀ i, (ρ i).PosSemidef) :
    chi p (fun i => evolve K (ρ i)) ≤ chi p ρ := by
  rw [chi_formula, chi_formula, evolve_average]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hz : p i = 0
  · simp [hz]
  have hs := support_average hp hρ hz
  have h := kraus_data_processing hk (hρ i) (average_pos hp hρ)
  rw [of_support hs, of_support (support_evolve K hs), EReal.coe_le_coe_iff] at h
  exact mul_le_mul_of_nonneg_left h (hp i)

theorem chi_le_log (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) :
    chi p ρ ≤ log (Fintype.card n) := by
  have h := EntropyContinuity.entropy_range (average_pos hp hρ) (average_trace ha ht)
  exact (sub_le_self _ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (EntropyContinuity.entropy_range (hρ i) (ht i)).1)).trans h.2

/-- The Born distribution of one finite measurement. -/
def readout (E : Y → Matrix n n ℂ) (ρ : Matrix n n ℂ) (y : Y) := (ρ * E y).trace.re

/-- Construct a channel with a classical register. Its y-th diagonal
entry is the Born probability of outcome y. -/
theorem measurement_channel {E : Y → Matrix n n ℂ} (he : ∀ y, (E y).PosSemidef)
    (hs : ∑ y, E y = 1) :
    ∃ K : Y × n → Matrix Y n ℂ, (∑ k, (K k)ᴴ * K k) = 1 ∧
      ∀ R : Matrix n n ℂ, evolve K R = diagonal (fun y => (R * E y).trace) := by
  let S := fun y => CFC.sqrt (E y)
  have square (y) : (S y)ᴴ * S y = E y := by
    have h : (S y)ᴴ = S y := (CFC.sqrt_nonneg (E y)).posSemidef.isHermitian
    rw [h]
    exact CFC.sqrt_mul_sqrt_self (E y) (he y).nonneg
  let K : Y × n → Matrix Y n ℂ :=
    fun k => Matrix.of fun a j => if a = k.1 then S k.1 k.2 j else 0
  refine ⟨K, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, ← hs]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← square y]
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, K]
  intro R
  have cell (a b y : Y) (i : n) :
      (K (y,i) * R * (K (y,i))ᴴ) a b =
        if a = y ∧ b = y then (S y * R * (S y)ᴴ) i i else 0 := by
    by_cases ha : a = y <;> by_cases hb : b = y <;>
      simp [Matrix.mul_apply, K, ha, hb]
  have tr (y : Y) : (S y * R * (S y)ᴴ).trace = (R * E y).trace := by
    rw [trace_mul_cycle, square, trace_mul_comm]
  ext a b
  rw [evolve, Fintype.sum_prod_type, diagonal_apply]
  simp only [Matrix.sum_apply, cell, ← Finset.ite_sum_zero]
  change (∑ y, if a = y ∧ b = y then (S y * R * (S y)ᴴ).trace else 0) = _
  simp [tr, ite_and, eq_comm]

variable {E : Y → Matrix n n ℂ}

/-- **Holevo's bound.** The mutual information between the classical
label and one measurement outcome is at most the Holevo quantity. -/
theorem holevo (hp : ∀ i, 0 ≤ p i) (hρ : ∀ i, (ρ i).PosSemidef)
    (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1) :
    Fano.information p (fun i => readout E (ρ i)) ≤ chi p ρ := by
  obtain ⟨L, hl, hd⟩ := measurement_channel he hs
  have hS (R : Matrix n n ℂ) (hR : R.PosSemidef) :
      vonNeumann 1 (evolve L R) = shannon 1 (readout E R) := by
    have h := vonNeumann_eq_diag_iff 1 zero_lt_one (evolve_pos L hR)
    rw [hd] at h ⊢
    unfold readout
    simpa only [diagonal_apply_eq] using h.mpr (by simp)
  have hav : readout E (average p ρ) = Fano.output p (fun i => readout E (ρ i)) :=
    funext fun _ => average_test _ _ _
  refine le_trans (le_of_eq ?_) (chi_evolve_le hl hp hρ)
  unfold chi Fano.information
  rw [evolve_average, hS _ (average_pos hp hρ), hav]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS _ (hρ i)]

theorem information_le_log (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1) :
    Fano.information p (fun i => readout E (ρ i)) ≤ log (Fintype.card n) :=
  (holevo hp hρ he hs).trans (chi_le_log hp ha hρ ht)

variable [DecidableEq X]

/-- Fano and Holevo together bound W equiprobable messages in N levels.
The error is the joint probability that the decoder guesses incorrectly. -/
theorem noisy_record_count (hw : 2 ≤ Fintype.card X)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1) (guess : Y → X) :
    let ε := Fano.error (Fano.uniform X) (fun i => readout E (ρ i)) guess
    (1 - ε) * log (Fintype.card X) ≤ log (Fintype.card n) + binEntropy ε := by
  let P := fun i => readout E (ρ i)
  have ho i := measurement_odds (ρ i) (hρ i) (ht i) E he hs
  have hp : ∀ i y, 0 ≤ P i y := fun i => (ho i).1
  have hq : ∀ i, ∑ y, P i y = 1 := fun i => (ho i).2
  have hl := Fano.fano hw hp hq guess
  have hu := information_le_log Fano.uniform_nonneg (Fano.uniform_sum (by omega)) hρ ht he hs
  have hpos : (1 : ℝ) < Fintype.card X := by exact_mod_cast hw
  have hm := log_le_log (sub_pos.mpr hpos) (sub_le_self _ zero_le_one)
  have hz : 0 ≤ Fano.error (Fano.uniform X) P guess :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (Fano.uniform_nonneg i) (hp i y)
  have h := mul_le_mul_of_nonneg_left hm hz
  dsimp only [P] at hl h ⊢
  linarith

end
end Theory.Holevo
