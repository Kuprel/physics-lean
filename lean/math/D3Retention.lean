import math.D3Survival

/-!
# A uniform lower bound on retained weight

Monotone alternating tails control the finite sum. A single
charge-one brane projects to zero. Every higher charge retains
strictly more than a third of its squared norm.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {N k r : ℕ}

theorem pairs (f : ℕ → ℝ) (m : ℕ) (p : ∀ i, 0 ≤ f i)
    (d : ∀ i, i+1 < m → f (i+1) ≤ f i) :
    0 ≤ ∑ i ∈ range m, (-1:ℝ)^i * f i := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero => simp
  | one => simpa using p 0
  | more m ih _ =>
    rw [add_comm m 2,sum_range_add]
    apply add_nonneg
    · norm_num [sum_range_succ]
      linarith [d 0 (by omega)]
    simp only [pow_add,show (-1:ℝ)^2 = 1 by norm_num,one_mul]
    exact ih (fun i => f (2+i)) (fun i => p _) (fun i h => d (2+i) (by omega))

theorem term_nonneg (N k r : ℕ) : 0 ≤ term N k r := by unfold term; positivity

theorem ratio_step (h : 0 < N) (k r : ℕ) :
    term N k (r+1) * (((r:ℝ)+1)*N) =
      term N k r * (((N-k+1:ℕ):ℝ) + r) := by
  rw [term,term,Nat.ascFactorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_succ r,pow_succ]
  have a : 0 < (N:ℝ) := by positivity
  field_simp

theorem term_shrinks (d : r+1 ≤ k) (h : k ≤ N) :
    term N k (r+1) * (r+1:ℝ) ≤ term N k r := by
  have u : 0 < N := by omega
  have b : ((N-k+1:ℕ):ℝ)+r ≤ N := by exact_mod_cast (show N-k+1+r ≤ N by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ))
  rw [mul_assoc,ratio_step u]
  exact mul_le_mul_of_nonneg_left b (term_nonneg _ _ _)

theorem monotone_term (d : r+1 ≤ k) (h : k ≤ N) : term N k (r+1) ≤ term N k r :=
  le_trans (le_mul_of_one_le_right (term_nonneg _ _ _) (by simp)) (term_shrinks d h)

theorem one_step (N k : ℕ) : term N k 1 = ((N-k+1:ℕ):ℝ)/N := by
  simp [as_choose]

theorem one_removed (h : 0 < N) : retained N 1 = 0 := by
  have d : N-1+1 = N := Nat.sub_add_cancel h
  simp [retained,Finset.sum_range_succ,one_step,d,show term N 1 0 = 1 by simp [term],h.ne']

theorem first_three (d : 2 ≤ k) (h : k ≤ N) :
    1 - term N k 1 + 2/3 * term N k 2 ≤ retained N k := by
  have z : term N k 0 = 1 := by simp [term]
  by_cases e : k = 2
  · subst k
    norm_num [retained,sum_range_succ,z]
    linarith [term_nonneg N 2 2]
  have g : 0 ≤ ∑ i ∈ range (k-3), (-1:ℝ)^i * term N k (4+i) :=
    pairs (fun i => term N k (4+i)) _ (fun _ => term_nonneg _ _ _)
      (fun i t => monotone_term (r := 4+i) (by omega) h)
  rw [retained,show k+1 = 4+(k-3) by omega,sum_range_add]
  simp only [pow_add,show (-1:ℝ)^4 = 1 by norm_num,one_mul]
  have w := term_shrinks (r := 2) (by omega : 2+1 ≤ k) h
  norm_num [sum_range_succ,z] at w ⊢
  linarith

theorem third (d : 2 ≤ k) (h : k ≤ N) : 1/3 < retained N k := by
  have u : 0 < N := by omega
  have a : 0 < (N:ℝ) := by positivity
  have b : term N k 1 < 1 := by
    rw [one_step,div_lt_one a]
    exact_mod_cast (show N-k+1 < N by omega)
  have q : term N k 1 ^ 2 ≤ 2 * term N k 2 := by
    have w := ratio_step u k 1
    norm_num at w
    have v : term N k 1 * N = ((N-k+1:ℕ):ℝ) := by rw [one_step,div_mul_cancel₀ _ a.ne']
    apply le_of_mul_le_mul_right _ a
    rw [sq,mul_assoc,v,Nat.cast_add,Nat.cast_one]
    nlinarith [term_nonneg N k 1]
  exact lt_of_lt_of_le (by nlinarith [sq_nonneg (1 - term N k 1)]) (first_three d h)

theorem lost (d : 0 < k) (h : k ≤ N) : retained N k < 1 := by
  let : NeZero N := ⟨by omega⟩
  let a := singleColumn N k h
  have ne : a ≠ zeroIndex positiveCharge := by
    unfold a singleColumn
    rw [dite_eq_left d]
    exact fun e => one_ne_zero (show (1:ℕ) = 0 from congrArg Sigma.fst e)
  have out := mt (basis_test a).mp ne
  have u := (sector N).norm_starProjection_apply_le (BosonLevels.basis a)
  have b := lt_of_le_of_ne u (mt ((sector N).mem_iff_norm_starProjection _).mpr out)
  rw [BosonLevels.orthonormal.1 _] at b
  rw [← basis_norm h]
  exact pow_lt_one₀ (norm_nonneg _) b (by decide)

theorem removed_iff [NeZero N] (j : Slot N) (h : positiveCharge j) :
    remove N (single j h) = 0 ↔ j.val = 1 := by
  have u : 0 < j.val := h
  rw [← norm_eq_zero,← sq_eq_zero_iff,survival j h]
  constructor
  · intro e
    by_contra ne
    have w := third (show 2 ≤ j.val by omega) (Nat.le_of_lt_succ j.isLt)
    linarith
  intro e
  rw [e,one_removed (NeZero.pos N)]

end
end Theory.Giant.Sea
