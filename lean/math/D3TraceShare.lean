import math.D3Overlap

/-!
# Single-particle weight before center projection

In the reciprocal factorial sum, isolate the lowest allowed hole.
Telescoping gives an exact formula and a uniform two-sided bound
on its relative contribution.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater

variable {N k r : ℕ}

def share (N k : ℕ) := 1 / ((N.descFactorial k:ℝ) * Slater.mass N k)

def remainder (N k : ℕ) : ℝ :=
  ((N-k+1:ℕ).ascFactorial (k-1) : ℝ) / ((N+1).ascFactorial (k-1):ℝ)

theorem split_overlap [NeZero N] (d : 1 < k) (h : k ≤ N) :
    overlap N k h = share N k / retained N k := by
  rw [exact_overlap d h,share,div_div]
  ring

theorem compare_products (h : k ≤ N) (u : r ≤ k) :
    (N-k+1).ascFactorial r * (N+r*k) ≤ (N+1).ascFactorial r * N := by
  induction r with
  | zero => simp
  | succ r ih =>
    let b := N-k+1+r
    have e : N+1+r = b+k := by dsimp [b]; omega
    have t : b ≤ N := by dsimp [b]; omega
    have w : b * (N+(r+1)*k) ≤ (b+k) * (N+r*k) := by
      nlinarith [Nat.mul_le_mul_right k t,Nat.zero_le (r*k*k)]
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ,e]
    calc
      _ = (b * (N+(r+1)*k)) * (N-k+1).ascFactorial r := by unfold b; ring
      _ ≤ ((b+k) * (N+r*k)) * (N-k+1).ascFactorial r := Nat.mul_le_mul_right _ w
      _ = (b+k) * ((N-k+1).ascFactorial r * (N+r*k)) := by ring
      _ ≤ (b+k) * ((N+1).ascFactorial r * N) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by ring

theorem tail_bound (d : 0 < k) (h : k ≤ N) :
    remainder N k * ((N:ℝ) + (k-1:ℝ)*k) ≤ N := by
  rw [remainder,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast Nat.ascFactorial_pos N (k-1)),
    mul_comm (N:ℝ),← show ((k-1:ℕ):ℝ) = (k:ℝ)-1 by
      rw [Nat.cast_sub (show 1 ≤ k from d),Nat.cast_one]]
  exact_mod_cast compare_products h (Nat.sub_le k 1)

theorem factorial_factors (d : 0 < k) (h : k ≤ N) :
    N.descFactorial k = N * (N-k+1).ascFactorial (k-1) := by
  have e : N.descFactorial k = (N-k+1).ascFactorial k := by
    rw [← Nat.add_descFactorial_eq_ascFactorial,Nat.sub_add_cancel h]
  cases k with
  | zero => omega
  | succ k =>
    rw [e,Nat.ascFactorial_succ,show N-(k+1)+1+k = N by omega]
    rfl

theorem telescoped (d : 0 < k) (h : k ≤ N) :
    ((k:ℝ)-1) * ((N.descFactorial k:ℝ) * Slater.mass N k) = N * (1 - remainder N k) := by
  have p : ((N-k+1:ℕ).ascFactorial (k-1):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos _ _).ne'
  rw [mul_left_comm,telescope N d,ratio_rising,ratio_rising,remainder,factorial_factors d h,
    Nat.cast_mul]
  rw [div_eq_mul_inv]
  field_simp

theorem share_bounds (d : 1 < k) (h : k ≤ N) :
    ((k:ℝ)-1)/N ≤ share N k ∧ share N k ≤ ((k:ℝ)-1)/N + 1/k := by
  have g : 0 < k := by omega
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have p : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast d)
  have b : 0 < ((N.descFactorial k:ℝ) * Slater.mass N k) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr h) (mass_pos (by omega) g)
  have r : 0 ≤ remainder N k := by rw [remainder]; positivity
  have z := telescoped g h
  have e : share N k * (1 - remainder N k) = ((k:ℝ)-1)/N := by
    rw [share,div_mul_eq_mul_div,one_mul,div_eq_div_iff b.ne' n.ne',z,mul_comm]
  have t : share N k * remainder N k ≤ 1/k := by
    have u := tail_bound g h
    rw [share,one_div,inv_mul_eq_div,div_le_div_iff₀ b (by positivity),one_mul]
    apply le_of_mul_le_mul_left _ p
    rw [z]
    linarith
  have m : 0 ≤ share N k := (one_div_pos.mpr b).le
  constructor <;> nlinarith

theorem share_floor (d : 0 < k) (h : k ≤ N) : 1/(k:ℝ) ≤ share N k := by
  have p : 0 < (N.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr h
  apply one_div_le_one_div_of_le (mul_pos p (mass_pos (by omega) d))
  rw [orbital_range,Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.Ico (N-k) N, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [ratio_rising,← div_eq_mul_inv,div_le_one (by exact_mod_cast Nat.ascFactorial_pos _ _)]
      have eq : N.descFactorial k = (N-k+1).ascFactorial k := by
        rw [← Nat.add_descFactorial_eq_ascFactorial,Nat.sub_add_cancel h]
      rw [eq]
      exact_mod_cast Nat.ascFactorial_le k (Nat.succ_le_succ (Finset.mem_Ico.mp hj).1)
    _ = k := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
        Nat.sub_sub_self h]

end
end Theory.Giant.Sea
