import math.WallDifferences

/-!
# From a single strong contrast to an interval of strong contrasts

The change per step is controlled on the scale W. This gives
an interval of length at least W/K on which a lower bound holds.
-/
namespace Theory.WallDifferences
noncomputable section
set_option autoImplicit false

open Finset

variable {g : ℕ → ℝ} {L W K N : ℕ} {S : ℝ}

theorem sustained (w : 0 < W) (s : 0 ≤ S)
    (h : S ≤ 2*cross g 1 W 0)
    (z : ∀ i, |8*(W:ℝ)*(rise g 1 (i+1)-rise g 1 i)| ≤ K*S)
    {i : ℕ} (p : i*K ≤ W) :
    S ≤ 4*cross g 1 W i := by
  have a (j : ℕ) : 4*(W:ℝ)*cross g 1 W 0 ≤
      4*W*cross g 1 W j + j*(K:ℝ)*S := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lo := (abs_le.mp (z j)).1
      have hi := (abs_le.mp (z (j+W))).2
      unfold cross at ih ⊢
      rw [show j.succ+W = j+W+1 by omega]
      push_cast
      linarith only [ih,lo,hi]
  have b : (i:ℝ)*K ≤ W := by exact_mod_cast p
  have q : 0 < (W:ℝ) := by exact_mod_cast w
  apply le_of_mul_le_mul_left _ q
  linarith only [a i,mul_le_mul_of_nonneg_right b s,mul_le_mul_of_nonneg_left h q.le]

theorem initial_average (w : 0 < W) (s : 0 ≤ S)
    (h : S ≤ 2*cross g 1 W 0)
    (z : ∀ i, |8*(W:ℝ)*(rise g 1 (i+1)-rise g 1 i)| ≤ K*S)
    (l : ∀ i < L, i*K ≤ W) :
    (L:ℝ)*S ≤ 4*cross g L W 0 := by
  have b := sum_le_sum (s := range L)
    (fun i u => sustained w s h z (l i (mem_range.mp u)))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at b
  have e := every_step g L W 0
  simp only [zero_add] at e
  rwa [e] at b

theorem prefix_bound (d : ∀ i, |32*rise g 1 i| ≤ N*S) (L i : ℕ) :
    |32*rise g L i| ≤ (L:ℝ)*(N*S) := by
  have h := sum_le_sum (s := range L) (fun j _ => d (i+j))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  refine le_trans ?_ ((abs_sum_le_sum_abs _ _).trans h)
  rw [← mul_sum,show ∑ j ∈ range L, rise g 1 (i+j) = rise g L i by
    simpa using total g 1 L i]

theorem small_average (n : 0 < N) (s : 0 ≤ S)
    (d : ∀ i, |32*rise g 1 i| ≤ N*S) (L W : ℕ) :
    ∃ j < N, 8*cross g L W (j*W) ≤ (L:ℝ)*S := by
  by_contra! high
  have q := sum_lt_sum_of_nonempty (s := range N) ⟨0,mem_range.mpr n⟩
    (fun j hj => high j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at q
  have h := across g L W N 0
  simp only [zero_add] at h
  simp_rw [swap g L W] at q
  rw [h,swap] at q
  unfold cross at q
  linarith only [q,(abs_le.mp (prefix_bound d L 0)).2,
    (abs_le.mp (prefix_bound d L (0+N*W))).1,show 0 ≤ (N:ℝ)*L*S by positivity]

end
end Theory.WallDifferences
