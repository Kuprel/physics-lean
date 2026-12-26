import math.DropletMomentOrder

/-!
# Integer certificates for the first two-reading reversal

The jth truncated sum is stored with the common denominator N^j j!.
A final rescaling gives all columns the same denominator N^N N!.
Thus a ratio comparison is checked by integer multiplication. Within
each order we only need adjacent legal charges, skipping charge q+1.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

def numerator (N k : ℕ) : ℕ → ℤ
  | 0 => (N-k).factorial
  | j+1 => numerator N k j * (N:ℤ) * (j+1:ℤ) +
    (-1:ℤ)^(j+1) * (N-k+(j+1)).factorial

def scaled (N k : ℕ) : ℤ :=
  numerator N k k * (N:ℤ)^(N-k) * (k+1).ascFactorial (N-k)

variable {N k l q : ℕ}

theorem numerator_eq (hn : 0 < N) (k j : ℕ) :
    (numerator N k j:ℝ) = (N:ℝ)^j*j.factorial*
      ∑ i ∈ Finset.range (j+1),
        (-1:ℝ)^i * (Nat.factorial (N-k+i):ℝ) / ((N:ℝ)^i * Nat.factorial i) := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    rw [numerator,Finset.sum_range_succ]
    push_cast
    rw [ih,mul_add ((N:ℝ)^(j+1)*(j+1).factorial),
      mul_div_cancel₀ _ (show (N:ℝ)^(j+1)*(j+1).factorial ≠ 0 by positivity)]
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem scaled_eq (hn : 0 < N) (hk : k ≤ N) :
    (scaled N k:ℝ) = ((N:ℝ)^N*N.factorial)*column N k := by
  rw [scaled,column]
  push_cast
  rw [numerator_eq hn]
  have e : ((k.factorial:ℝ)*(k+1).ascFactorial (N-k)) = (N.factorial:ℝ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial k (N-k)).trans
      (congrArg Nat.factorial (Nat.add_sub_of_le hk))
  have p : (N:ℝ)^k * N^(N-k) = (N:ℝ)^N := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [← e,← p]
  ring

theorem scaled_le (hn : 0 < N) (hk : k ≤ N) (hl : l ≤ N) (ka : k ≠ 1) (la : l ≠ 1) :
    scaled N (k-q)*scaled N l ≤ scaled N (l-q)*scaled N k ↔
    target N k q ≤ target N l q := by
  rw [target,target,div_le_div_iff₀ (positive hk ka) (positive hl la)]
  have h : 0 < ((N:ℝ)^N*N.factorial)^2 := by positivity
  rw [← mul_le_mul_iff_right₀ h]
  rw [← Int.cast_le (R := ℝ),Int.cast_mul,Int.cast_mul,scaled_eq hn (show k-q ≤ N by omega),
    scaled_eq hn hl,scaled_eq hn (show l-q ≤ N by omega),scaled_eq hn hk]
  ring_nf

def prev (k q : ℕ) := if k = q+2 then q else k-1

def testOrder (N : ℕ) : Bool :=
  (List.range (N+1)).all fun k => (List.range (k+1)).all fun q =>
    decide (2 ≤ q ∧ q+2 ≤ k →
      scaled N (k-q) * scaled N (prev k q) ≤ scaled N (prev k q-q) * scaled N k)

theorem step_le (hn : 0 < N) (ok : testOrder N = true) (hk : k ≤ N)
    (hq : 2 ≤ q) (h : q+2 ≤ k) : target N k q ≤ target N (prev k q) q := by
  have a := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a q (List.mem_range.mpr (by omega)))
  have hp : q ≤ prev k q ∧ prev k q < k := by unfold prev; split <;> omega
  exact (scaled_le hn hk (by omega) (by omega) (by omega)).mp (b ⟨hq,h⟩)

theorem order_le (hn : 0 < N) (ok : testOrder N = true) (hk : k ≤ N)
    (hq : 2 ≤ q) (hl : q ≤ l) (hlk : l ≤ k) (el : l-q ≠ 1) (ek : k-q ≠ 1) :
    target N k q ≤ target N l q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases hlk.eq_or_lt with e|e
    · rw [e]
    have hp : l ≤ prev k q ∧ prev k q < k ∧ prev k q-q ≠ 1 := by
      unfold prev
      split <;> omega
    exact (step_le hn ok hk hq (by omega)).trans
      (ih _ hp.2.1 (by omega) hp.1 hp.2.2)

set_option maxHeartbeats 5000000 in
theorem below26 : (List.range 26).all testOrder = true := by decide +kernel

theorem reversal : ¬fits 26 {(6,2),(5,2)} := by
  intro h
  have bad := (scaled_le (N := 26) (k := 6) (l := 5) (q := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (necessary h (by decide))
  exact (by decide +kernel : ¬scaled 26 (6-2)*scaled 26 5 ≤ scaled 26 (5-2)*scaled 26 6) bad

end
end Theory.Droplet.MomentFit
