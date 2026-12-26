import Mathlib
import math.Irreducible

/-!
# Lower bounds and repeated samples

A lower bound on attainable totals rules out a negative slope along
any family of arbitrarily large batches with arbitrarily small excess
per sample. Only a cofinal set of batch sizes is needed.
-/
namespace Theory.RepeatedSamples
open Set

/-- A rate attainable from above along arbitrarily large batches. -/
def Approaches (R : ℕ → ℝ → Prop) (a x : ℝ) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, N ≤ n ∧ ∃ e, R n e ∧ e ≤ a + n * (x + ε)

/-- Totals may be unbounded below. What matters for the sign of a rate
is that no fixed negative amount per copy persists in large batches. -/
def NoLinearLoss (R : ℕ → ℝ → Prop) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e, R n e → a - n * δ ≤ e

variable {R : ℕ → ℝ → Prop} {a x : ℝ}

theorem noLinearLoss_of_floor {L : ℝ} (lower : ∀ n e, R n e → L ≤ e) :
    NoLinearLoss R a := by
  intro δ hδ
  obtain ⟨N,hN⟩ := exists_nat_gt ((a - L) / δ)
  refine ⟨N,fun n hn e he => ?_⟩
  have h : (a - L) / δ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  linarith [(div_lt_iff₀ hδ).mp h, lower n e he]

theorem Approaches.nonnegative (batches : Approaches R a x)
    (lower : NoLinearLoss R a) : 0 ≤ x := by
  by_contra! neg
  have pos : 0 < -x / 3 := by linarith
  obtain ⟨N,hN⟩ := lower _ pos
  obtain ⟨n,hn,e,he,le⟩ := batches (N+1) _ pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  linarith [hN n (by omega) e he,mul_neg_of_pos_of_neg hn' neg]

/-- This tail condition is exact when testing all attainable rates. -/
theorem noLinearLoss_iff : NoLinearLoss R a ↔ ∀ x, Approaches R a x → 0 ≤ x := by
  refine ⟨fun h _ hx => hx.nonnegative h,fun h => ?_⟩
  by_contra bad
  unfold NoLinearLoss at bad
  push Not at bad
  obtain ⟨δ,hδ,low⟩ := bad
  apply (neg_neg_of_pos hδ).not_ge
  apply h
  intro N ε hε
  obtain ⟨n,hn,e,he,lt⟩ := low N
  exact ⟨n,hn,e,he,by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le]⟩

theorem slope_nonnegative {x offset : ℝ} {S : Set ℝ}
    (lower : BddBelow S)
    (batches : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, N ≤ n ∧ ∃ e ∈ S, e ≤ offset + n * (x + ε)) : 0 ≤ x := by
  obtain ⟨L,hL⟩ := lower
  exact Approaches.nonnegative (R := fun _ e => e ∈ S) (a := offset) batches
    (noLinearLoss_of_floor (L := L) fun _ _ he => hL he)

/-- Appending a single copy suffices. No rule for merging two arbitrary
batches is needed. -/
theorem repeat_succ (one : R 1 (a+x))
    (step : ∀ n e, R n e → R (n+1) (e+x)) :
    ∀ n : ℕ, 0 < n → R n (a + n * x) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | k
    · simpa using one
    · have more := step _ _ (ih (Nat.succ_pos k))
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using more

theorem approaches_of_succ (one : R 1 (a+x))
    (step : ∀ n e, R n e → R (n+1) (e+x)) : Approaches R a x := by
  intro N ε hε
  refine ⟨N+1, Nat.le_succ _, _, repeat_succ one step _ (Nat.succ_pos N), ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
    (by positivity))

/-- If the single-copy excess is available and the set of excesses
is closed under addition, then every positive multiplicity occurs. -/
theorem repeat_add {S : Set ℝ} {a x : ℝ}
    (one : a + x ∈ S)
    (add : ∀ y z, y ∈ S → z ∈ S → y + z - a ∈ S) :
    ∀ n : ℕ, 0 < n → a + n * x ∈ S := by
  apply repeat_succ (R := fun _ e => e ∈ S) one
  intro _ e he
  simpa only [show e + (a+x) - a = e+x by ring] using add _ _ he one

/-- A lower bound and closure under addition relative to an origin
force the origin itself to be a lower bound, even if it is unattained. -/
theorem origin_is_floor {S : Set ℝ} {a : ℝ}
    (lower : BddBelow S)
    (add : ∀ y z, y ∈ S → z ∈ S → y + z - a ∈ S) :
    ∀ y ∈ S, a ≤ y := by
  intro y hy
  apply sub_nonneg.mp
  refine slope_nonnegative (offset := a) lower (fun N ε hε => ?_)
  have one : a + (y-a) ∈ S := by simpa using hy
  refine ⟨N+1,Nat.le_succ _,_,repeat_add one add (N+1) (Nat.succ_pos _),?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
    (by positivity))

/-- A linear model has a bounded range exactly when its slope is nonnegative. -/
theorem affine_range_bdd (a x : ℝ) :
    BddBelow (range fun n : ℕ => a + n * x) ↔ 0 ≤ x := by
  constructor
  · intro h
    refine slope_nonnegative (offset := a) h fun N ε hε => ?_
    refine ⟨N, le_rfl, _, mem_range_self N, ?_⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
      (by positivity))
  · intro hx
    refine ⟨a, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_add_of_nonneg_right (by positivity)

end Theory.RepeatedSamples
