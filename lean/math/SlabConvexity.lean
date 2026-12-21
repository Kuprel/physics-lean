import math.SlabDifference
import math.StepSupport

/-!
# Control of high differences on a sufficiently long interval

A bounded sequence whose even differences are nonnegative behaves
like a moment sequence away from the far endpoint. Each pair of
additional differences costs at most the initial bound divided
by the requested order plus one. The required length is finite and
may be chosen before the volume limit.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open StepIntervals

def rangeNeeded (n : ℕ) := (n+1)*2^(2*n)+2

variable {B : ℝ} {v : ℕ → ℝ} {n k : ℕ}

theorem range_pos (n : ℕ) : 2 ≤ rangeNeeded n := by unfold rangeNeeded; omega

theorem doubling (v : ℕ → ℝ) (k i : ℕ) :
    diff (2*(k+1)) v i = diff (2*k) v i - 2*diff (2*k) v (i+1) + diff (2*k) v (i+2) := by
  rw [Nat.mul_succ,diff,diff,diff]
  ring

theorem even_rising (p : ∀ j, j ≤ rangeNeeded n → 0 ≤ diff (2*(k+1)) v j) :
    Rising (rangeNeeded n) (diff (2*k) v) := by
  intro j b
  have e := p j (by omega)
  rw [doubling] at e
  linarith only [e]

theorem slope_cap (b : 0 ≤ B) (u : ∀ i, |v i| ≤ B) (a : k ≤ n)
    (p : 0 ≤ diff (2*k) v 1) (s : Rising (rangeNeeded n) (diff (2*k) v)) :
    diff (2*k) v 2 - diff (2*k) v 1 ≤ B/((n:ℝ)+1) := by
  have m := s.support (n := 1) (range_pos n) (rangeNeeded n) le_rfl
  have t := geometric (f := v) (B := B) (r := 1) (fun j => by simpa using u j)
    (2*k) (rangeNeeded n)
  rw [one_pow,mul_one,one_add_one_eq_two] at t
  have w : B*2^(2*k) ≤ B*2^(2*n) := by gcongr; norm_num
  have e := m.trans ((le_abs_self _).trans (t.trans w))
  unfold tangent step rangeNeeded at e
  push_cast at e
  rw [le_div_iff₀ (by positivity)]
  by_cases r : diff (2*k) v 2 - diff (2*k) v 1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg r (by positivity)).trans b
  have h := lt_of_not_ge r
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(2*n) by positivity)
  linarith only [p,e,h]

theorem boundary_cost (b : 0 ≤ B) (u : ∀ i, |v i| ≤ B)
    (m : ∀ j, j ≤ n → ∀ i, i ≤ rangeNeeded n → 0 ≤ diff (2*j) v i) (a : k ≤ n) :
    diff (2*k) v 0 ≤ B + k*(B/((n:ℝ)+1)) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,diff,Nat.cast_zero,zero_mul,add_zero] using (abs_le.mp (u 0)).2
  | succ k ih =>
    have w := m k (by omega) 1 (by have := range_pos n; omega)
    have g := slope_cap b u (Nat.le_of_succ_le a) w (even_rising (m _ a))
    rw [doubling,Nat.cast_succ]
    linarith only [ih (by omega),g,w]

theorem bounded (b : 0 ≤ B) (u : ∀ i, |v i| ≤ B)
    (m : ∀ j, j ≤ n → ∀ i, i ≤ rangeNeeded n → 0 ≤ diff (2*j) v i) :
    |diff (2*n) v 0| ≤ 2*B := by
  rw [abs_of_nonneg (m n le_rfl 0 (Nat.zero_le _))]
  refine (boundary_cost b u m le_rfl).trans ?_
  rw [← mul_div_assoc]
  have p : n*B/((n:ℝ)+1) ≤ B := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end
end Theory.SlabDifference
