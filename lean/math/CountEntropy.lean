import math.CountCells

/-!
# Uniform finite binomial entropy bounds by comparison with the modal term
-/
namespace Theory.CountCells
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology Classical
noncomputable section

def weight (n : ℕ) (p : ℝ) (i : ℕ) := p^i * (1-p)^(n-i) * (n.choose i : ℝ)

theorem total_weight (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (n+1), weight n p i = 1 := by
  unfold weight
  rw [← add_pow, add_sub_cancel, one_pow]

theorem weight_ratio (p : ℝ) {i n : ℕ} (hi : i < n) :
    weight n p (i+1) * ((i+1:ℝ)*(1-p)) = weight n p i * (((n:ℝ)-i)*p) := by
  have h : (n.choose (i+1):ℝ) * (i+1:ℝ) = (n.choose i : ℝ)*((n:ℝ)-i) := by
    simpa [Nat.cast_sub hi.le] using congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq n i)
  unfold weight
  rw [show n-i = n-(i+1)+1 by omega, pow_succ, pow_succ]
  linear_combination (p^i * p * (1-p)^(n-(i+1)) * (1-p)) * h

/-- The term with index k is maximal when the mean is k. -/
theorem mode {n k i : ℕ} {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hk : k ≤ n) (he : (n:ℝ)*p = k) (hi : i ≤ n) : weight n p i ≤ weight n p k := by
  have p0 := hp.1
  have p1 := sub_pos.mpr hp.2
  have nn (j) : 0 ≤ weight n p j := by unfold weight; positivity
  rcases le_total i k with h|h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ)*(1-p) by positivity)
      rw [weight_ratio p (hj.trans_le hk)]
      apply mul_le_mul_of_nonneg_left _ (nn _)
      have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      nlinarith
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ)*(1-p) by positivity)
      rw [weight_ratio p (show j < n by omega)]
      apply mul_le_mul_of_nonneg_left _ (nn _)
      have h' : (k:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [hp.2]

theorem mode_bounds {n k : ℕ} {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hk : k ≤ n) (he : (n:ℝ)*p = k) :
    1 ≤ (n+1:ℝ)*weight n p k ∧ weight n p k ≤ 1 := by
  constructor
  · have h : (∑ i ∈ Finset.range (n+1), weight n p i) ≤
        ∑ _i ∈ Finset.range (n+1), weight n p k :=
      Finset.sum_le_sum fun i hi => mode hp hk he (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simpa [total_weight] using h
  · have h : ∀ j ∈ Finset.range (n+1), 0 ≤ weight n p j := by
      have := hp.1
      have := sub_pos.mpr hp.2
      intro j _
      unfold weight
      positivity
    exact (Finset.single_le_sum h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_eq
      (total_weight n p)
theorem log_weight {n k : ℕ} {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hk : k ≤ n) (he : (n:ℝ)*p = k) :
    log (weight n p k) = log (n.choose k) - n * binEntropy p := by
  have h0 := hp.1
  have h1 := sub_pos.mpr hp.2
  have h2 := Nat.choose_pos hk
  rw [weight, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub hk, binEntropy, log_inv, log_inv, ← he]
  ring

theorem log_card {n k : ℕ} (hk : k ≤ n) :
    n * binEntropy ((k:ℝ)/n) - log (n+1) ≤ log (n.choose k) ∧
      log (n.choose k) ≤ n * binEntropy ((k:ℝ)/n) := by
  have hL : 0 ≤ log (n+1) := log_nonneg (by simp)
  by_cases h0 : k = 0
  · subst k
    simp [hL]
  have hn : 0 < (n:ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hk
  rcases lt_or_eq_of_le hk with h|rfl
  · have hp : (k:ℝ)/n ∈ Ioo (0:ℝ) 1 :=
      ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast h)⟩
    have he : (n:ℝ)*((k:ℝ)/n) = k := mul_div_cancel₀ _ hn.ne'
    have wp : 0 < weight n ((k:ℝ)/n) k := by
      have := Nat.choose_pos hk
      have := sub_pos.mpr hp.2
      unfold weight
      positivity
    obtain ⟨H,K⟩ := mode_bounds hp hk he
    have hl := log_le_log zero_lt_one H
    have hu := log_le_log wp K
    rw [log_mul (by positivity) wp.ne', log_one, log_weight hp hk he] at hl
    rw [log_one, log_weight hp hk he] at hu
    constructor <;> linarith
  · simp [div_self hn.ne', hL]

theorem mass_pos {n k : ℕ} (hk : k ≤ n) : 0 < mass n k := by
  have := Nat.choose_pos hk
  unfold mass
  positivity

theorem log_mass {n k : ℕ} (hk : k ≤ n) :
    log (mass n k) = log (n.choose k) - n * log 2 := by
  have := Nat.choose_pos hk
  rw [mass, log_mul (by positivity) (by positivity), log_pow, one_div, log_inv]
  ring


end
end Theory.CountCells
