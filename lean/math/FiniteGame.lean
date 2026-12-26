import Mathlib
import math.Irreducible

/-!
# Bounded integer searches for strict row mixtures

For a rational payoff matrix with n rows, enumerate row weights
from 0 to N. If no choice makes every column strictly positive,
every probability vector has a column of payoff at most n B / N.
Here B bounds the entries in absolute value. The floor construction
never has to round a probability up.
-/
namespace Theory.FiniteGame
set_option autoImplicit false

variable {n N : ℕ} (M : Fin n → Fin n → ℚ)

/-- A finite decision using only the given matrix and integer arithmetic. -/
def wins (N : ℕ) : Bool :=
  decide (∃ w : Fin n → Fin (N+1), ∀ j, 0 < ∑ i, ((w i).val : ℚ)*M i j)

theorem wins_iff :
    wins M N = true ↔
      ∃ w : Fin n → Fin (N+1), ∀ j, 0 < ∑ i, ((w i).val : ℝ)*(M i j : ℝ) := by
  rw [wins,decide_eq_true_eq]
  apply exists_congr
  intro w
  apply forall_congr'
  intro j
  norm_cast

theorem round {B : ℝ} (bound : ∀ i j, |(M i j:ℝ)| ≤ B)
    (p : Fin n → ℝ) (h : ∀ i, 0 ≤ p i) (q : ∑ i, p i = 1)
    (good : ∀ j, (n:ℝ)*B < (N:ℝ) * ∑ i, p i * (M i j:ℝ)) :
    wins M N = true := by
  have b (i : Fin n) : p i ≤ 1 := by
    rw [← q]
    exact Finset.single_le_sum (f := p) (fun k _ => h k) (Finset.mem_univ _)
  let w (i : Fin n) : Fin (N+1) := ⟨⌊(N:ℝ)*p i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (b i)))⟩
  refine (wins_iff M).mpr ⟨w,fun j => ?_⟩
  have e (i : Fin n) :
      (N:ℝ) * (p i * (M i j:ℝ)) ≤ B + ((w i).val : ℝ)*(M i j:ℝ) := by
    have z : 0 ≤ (N:ℝ)*p i - (w i).val :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (h i)))
    have t : (N:ℝ)*p i - (w i).val ≤ 1 := by
      change (N:ℝ)*p i - (⌊(N:ℝ)*p i⌋₊:ℝ) ≤ 1
      linarith [Nat.lt_floor_add_one ((N:ℝ)*p i)]
    have k := (mul_le_mul_of_nonneg_left (le_abs_self (M i j:ℝ)) z).trans
      ((mul_le_of_le_one_left (abs_nonneg _) t).trans (bound i j))
    linarith only [k]
  have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at r
  linarith only [r,good j]

theorem normalized {B δ : ℝ} (b : ∀ i j, |(M i j:ℝ)| ≤ B) (size : (n:ℝ)*B ≤ (N:ℝ)*δ)
    (a : Fin n → ℝ) (h : ∀ i, 0 ≤ a i)
    (good : ∀ j, 0 < ∑ i, a i * ((M i j:ℝ)-δ)) (k : 0 < N) :
    wins M N = true := by
  by_cases e : n = 0
  · subst n
    exact (wins_iff M).mpr ⟨Fin.elim0,fun j => Fin.elim0 j⟩
  have t : 0 < ∑ i, a i := by
    by_contra! r
    have z (i : Fin n) : a i = 0 := le_antisymm
      ((Finset.single_le_sum (f := a) (fun j _ => h j) (Finset.mem_univ i)).trans r) (h i)
    simpa [z] using good ⟨0,Nat.pos_of_ne_zero e⟩
  apply round M b (fun i => a i / ∑ r, a r) (fun i => div_nonneg (h i) t.le)
  · rw [← Finset.sum_div,div_self t.ne']
  intro j
  apply size.trans_lt
  apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr k)
  have v := good j
  simp_rw [mul_sub] at v
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at v
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,lt_div_iff₀ t,mul_comm]
  exact sub_pos.mp v

def bound : ℚ := ∑ i, ∑ j, |M i j|

def budget (δ : ℚ) : ℕ := ⌈(n:ℚ)*bound M/δ⌉₊ + 1

theorem covers (i j : Fin n) : |(M i j:ℝ)| ≤ bound M := by
  norm_cast
  apply le_trans (Finset.single_le_sum (s := Finset.univ) (f := fun k => |M i k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (s := Finset.univ) (f := fun r => ∑ k, |M r k|)
    (fun r _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)

theorem complete {δ : ℚ} (d : 0 < δ) (a : Fin n → ℝ) (h : ∀ i, 0 ≤ a i)
    (good : ∀ j, 0 < ∑ i, a i * ((M i j:ℝ)-δ)) :
    wins M (budget M δ) = true := by
  refine normalized M (covers M) ?_ a h good (Nat.succ_pos _)
  have v : (n:ℚ)*bound M ≤ (budget M δ:ℚ)*δ := by
    rw [← div_le_iff₀ d]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact_mod_cast v

end Theory.FiniteGame
