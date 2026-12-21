import math.DetectorPacking

/-!
# Accumulation of a small score

For a unit difference target with squared one-step cost U, sum N
disjoint odd detectors of width W, giving each coefficient 1/2.
The score of this sum is at least N/2 times the original score less
(NW)²U. When tU ≤ B V, a score of W V/(C√t) therefore suffices
for fixed fractional capture inside the original width budget C√t.
-/
namespace Theory.WallGain
noncomputable section
set_option autoImplicit false
open Finset Real

variable {N w : ℕ} {a U V q Q W B C t : ℝ}

theorem accumulated (f : ℕ → ℝ) (n : 0 < N) (p : 0 < w) (h : 0 ≤ a)
    (changes : ∀ m ≤ N, ∀ j < w,
      4*((N:ℝ)*w)*(∑ i : Fin m, (f (i.val*w+j)-f (i.val*w+j+1))) ≤
        4*((N:ℝ)*w)^2*U + m*a)
    (cost : (∑ i : Fin N, f (i.val*w)) - (N:ℝ)*a/4 ≤ Q) :
    (N:ℝ)*(2*f 0-a) ≤ 2*Q + 2*((N:ℝ)*w)^2*U := by
  have one (m : ℕ) (b : m ≤ N) : 4*(f 0-f (m*w)) ≤ a+4*N*(w:ℝ)^2*U := by
    have r := sum_le_sum (s := range w) (fun i hi => changes m b i (mem_range.mp hi))
    rw [← mul_sum,DetectorPacking.offsets,sum_const,card_range,nsmul_eq_mul] at r
    have v := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast b) h
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)*w by positivity)
    linarith only [r,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) w)]
  have r := sum_le_sum (s := univ) (fun i _ => one (i : Fin N).val i.isLt.le)
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  linarith only [r,cost]

def span (B C : ℝ) := min (C/2) (1/(8*B*C))

def fraction (B C : ℝ) := span B C/(4*C)

theorem span_pos (b : 0 < B) (c : 0 < C) : 0 < span B C := by
  unfold span
  positivity

theorem fraction_pos (b : 0 < B) (c : 0 < C) : 0 < fraction B C := by
  unfold fraction
  exact div_pos (span_pos b c) (by positivity)

theorem enough (b : 0 < B) (c : 0 < C) (s : 0 < t) (v : 0 < V)
    (p : 0 < W) (u : t*U ≤ B*V) (g : W*V ≤ C*√t*q) :
    fraction B C*V ≤ q ∨
      ∃ N : ℕ, 0 < N ∧ ((N:ℝ)*W)^2 ≤ C^2*t ∧
        2*(fraction B C*V) + 2*((N:ℝ)*W)^2*U ≤ N*q := by
  have r := sqrt_pos.mpr s
  have a := span_pos b c
  have l : span B C ≤ C/2 := min_le_left _ _
  have k : 8*B*C*span B C ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  by_cases z : span B C * √t ≤ W
  · left
    apply le_of_mul_le_mul_left _ (mul_pos c r)
    apply le_trans _ g
    unfold fraction
    field_simp
    linarith only [z,p]
  right
  let N := ⌈span B C * √t / W⌉₊
  have i : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have j : span B C * √t ≤ (N:ℝ)*W := (div_le_iff₀ p).mp (Nat.le_ceil _)
  have m : (N:ℝ)*W ≤ 2*span B C * √t := by
    have h : (N:ℝ)-1 < span B C * √t / W :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    linarith only [(lt_div_iff₀ p).mp h,z]
  have n : 0 < (N:ℝ) := by exact_mod_cast i
  refine ⟨N,i,?_,?_⟩
  · have h : (N:ℝ)*W ≤ C*√t := m.trans (mul_le_mul_of_nonneg_right (by linarith only [l]) r.le)
    simpa only [mul_pow,sq_sqrt s.le] using pow_le_pow_left₀ (by positivity) h 2
  have target : span B C*V ≤ C*(N:ℝ)*q := by
    apply le_of_mul_le_mul_right _ r
    linarith only [mul_le_mul_of_nonneg_right j v.le,mul_le_mul_of_nonneg_left g n.le]
  have small : 4*(N:ℝ)*W*C*√t*U ≤ V := by
    calc
      _ ≤ 4*((N:ℝ)*W)*C*√t*(B*V/t) := by
        rw [← mul_assoc 4]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ s).mpr (by rwa [mul_comm])) (by positivity)
      _ ≤ 4*(2*span B C*√t)*C*√t*(B*V/t) := by gcongr
      _ = 8*B*C*span B C*V := by
        field_simp
        ring_nf
        rw [sq_sqrt s.le]
      _ ≤ V := mul_le_of_le_one_left v.le k
  have cost : 4*(N:ℝ)*W^2*U ≤ q := by
    apply le_of_mul_le_mul_left _ (mul_pos c r)
    linarith only [mul_le_mul_of_nonneg_right small p.le,g]
  unfold fraction
  apply le_of_mul_le_mul_left _ c
  rw [show C*(2*(span B C/(4*C)*V)+2*((N:ℝ)*W)^2*U) =
    span B C*V/2+2*C*((N:ℝ)*W)^2*U by field_simp; ring]
  linarith only [target,mul_le_mul_of_nonneg_left cost (mul_pos c n).le]

end
end Theory.WallGain
