import Mathlib

/-!
# Lower bounds and repeated samples

A lower bound on attainable totals rules out a negative slope along
any family of arbitrarily large batches with arbitrarily small excess
per sample. Only a cofinal set of batch sizes is needed.
-/
namespace Theory.RepeatedSamples
open Set

theorem slope_nonnegative {x offset : ℝ} {S : Set ℝ}
    (lower : BddBelow S)
    (batches : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, N ≤ n ∧ ∃ e ∈ S, e ≤ offset + n * (x + ε)) : 0 ≤ x := by
  obtain ⟨L,hL⟩ := lower
  by_contra! neg
  have pos : 0 < -x / 2 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((offset - L) / (-x / 2))
  obtain ⟨n,hn,e,he,le⟩ := batches N _ pos
  have h : (offset - L) / (-x / 2) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  linarith [(div_lt_iff₀ pos).mp h, show L ≤ e from hL he]

/-- If the single-copy excess is available and the set of excesses
is closed under addition, then every positive multiplicity occurs. -/
theorem repeat_add {S : Set ℝ} {a x : ℝ}
    (one : a + x ∈ S)
    (add : ∀ y z, y ∈ S → z ∈ S → y + z - a ∈ S) :
    ∀ n : ℕ, 0 < n → a + n * x ∈ S := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | k
    · simpa using one
    · have step := add _ _ (ih (Nat.succ_pos k)) one
      convert step using 1
      push_cast
      ring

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
