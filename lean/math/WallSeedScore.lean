import math.WallDifferences

/-!
# Longitudinal sums of a single detector

A row of length L turns a mixed second difference into a gradient
contrast. The price of the row is at most L times a bound on a row
sum of the correlation matrix.
-/
namespace Theory.WallDifferences
noncomputable section
set_option autoImplicit false

open Finset

variable {g : ℕ → ℝ} {L W K N : ℕ} {S : ℝ}

theorem split_drop (g : ℕ → ℝ) (L : ℕ) :
    cross g L L 0 = cross g L (3*L) 0 - cross g L (2*L) L := by
  unfold cross
  rw [zero_add,zero_add,show 3*L=L+2*L by omega]
  ring

theorem seed_choice {x b : ℝ} (high : x ≤ 2*cross g L L 0-b) :
    ∃ J : ℕ, (J=2 ∨ J=3) ∧ ∃ i : ℕ, x+b ≤ 4*|cross g L (J*L) i| := by
  rw [split_drop] at high
  rcases le_total (|cross g L (3*L) 0|) (|cross g L (2*L) L|) with h|h
  · exact ⟨2,Or.inl rfl,L,by
      linarith only [high,h,le_abs_self (cross g L (3*L) 0),neg_le_abs (cross g L (2*L) L)]⟩
  exact ⟨3,Or.inr rfl,0,by
    linarith only [high,h,le_abs_self (cross g L (3*L) 0),neg_le_abs (cross g L (2*L) L)]⟩

theorem seed_price {X b A : ℝ} (l : 0 < L) (x : 0 < X) (q : 0 ≤ b)
    (h : X+b ≤ 4*|A|) :
    ∃ B : ℝ, 0 < B ∧ (L:ℝ)*b ≤ B ∧ X/4*B ≤ (L:ℝ)*A^2 := by
  have a : 0 < |A| := by linarith only [x,q,h]
  have k : X/4*b ≤ A^2 := by
    have m := pow_le_pow_left₀ (add_nonneg x.le q) h 2
    rw [mul_pow,sq_abs] at m
    linarith only [m,sq_nonneg (X-b)]
  refine ⟨(L:ℝ)*A^2/(X/4),div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero
    (abs_pos.mp a))) (by positivity),?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) L)]
  rw [mul_div_cancel₀ _ (show X/4 ≠ 0 by positivity)]

theorem seed_scale {X b A B : ℝ} (l : 0 < L) (p : 0 < B)
    (c : b ≤ (L:ℝ)*B) (a : X*B ≤ L*A^2) :
    ∃ r : ℝ, X ≤ (L:ℝ)^2*(2*r*A-r^2*b) := by
  let r := A/((L:ℝ)*B)
  refine ⟨r,?_⟩
  calc
    _ ≤ (L:ℝ)^2*(2*r*A-r^2*((L:ℝ)*B)) := by
      unfold r
      field_simp
      linarith only [a]
    _ ≤ _ := by gcongr

end
end Theory.WallDifferences
