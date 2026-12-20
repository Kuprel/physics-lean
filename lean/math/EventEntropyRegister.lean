import math.EventEntropySwap

/-!
# A unitary memory with a fixed alphabet

Microscopic labels at depth n are all strings of length n.
Adding one letter multiplies the state count by the alphabet size.
Exchange every state of the smaller sector with a distinct state
of the larger one and leave the other basis elements fixed.
-/
namespace Theory.EventGeometry.Entropy.Register
noncomputable section
open Real Set Filter Topology

open Matrix

variable {n m b : ℕ}

def exchange (h : n ≤ m) : Sectors n m → Sectors n m
  | .inl i => .inr (i.castLE h)
  | .inr j => if v : j.val < n then .inl ⟨j.val,v⟩ else .inr j

theorem inverse (h : n ≤ m) : Function.Involutive (exchange h) := by
  intro x
  cases x with
  | inl i => simp [exchange,i.isLt]
  | inr j =>
    by_cases w : j.val < n
    · simp [exchange,w]
    simp [exchange,w]

def gate (h : n ≤ m) : Scatter n m :=
  Scatter.perm (Function.Involutive.toPerm _ (inverse h))

theorem unit (h : n ≤ m) (p : 0 < n) : (gate h).absorb = 1 := by
  have u (i j : Fin n) : (gate h).chance (.inl i) (.inl j) = 0 := by
    simp [gate,Scatter.chance,Scatter.perm,Equiv.Perm.permMatrix,exchange]
  have c (j : Fin n) : (∑ i : Fin m, (gate h).chance (.inr i) (.inl j)) = 1 := by
    have k := (gate h).col (.inl j)
    simpa [Sectors,Fintype.sum_sum_type,u] using k
  rw [Scatter.absorb]
  simp [c,div_self (show (n:ℝ) ≠ 0 by positivity)]

abbrev Memory (b n : ℕ) := Fin n → Fin b
def states (b n : ℕ) := Fintype.card (Memory b n)

theorem count (n b : ℕ) : states b n = b^n := by
  simp [states,Memory]

variable (a : 1 < b)

theorem nonempty (a : 1 < b) (n : ℕ) : 0 < states b n := by
  rw [count]
  exact pow_pos (by omega) _

theorem grows (a : 1 < b) (n : ℕ) : states b n ≤ states b (n+1) := by
  rw [count,count,pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)

def process (a : 1 < b) : States where
  count := states b
  pos := nonempty a
  U n := gate (grows a n)
  signal n := by
    have k := (gate (grows a n)).balance (nonempty a n) (nonempty a _)
    rw [unit _ (nonempty a n),mul_one] at k
    exact pos_of_mul_pos_right (k ▸ (by exact_mod_cast nonempty a n : 0 < (states b n:ℝ)))
      (Nat.cast_nonneg _)

theorem entropy (n : ℕ) : (process a).entropy n = n * log b := by
  change log (states b n) = _
  rw [count,Nat.cast_pow,log_pow]

theorem probabilities (n : ℕ) :
    ((process a).U n).absorb = 1 ∧ ((process a).U n).emit = 1/(b:ℝ) ∧
    (process a).odds n = b ∧ (process a).net n = b-1 := by
  have x : ((process a).U n).absorb = 1 := unit _ (nonempty a n)
  have v : (process a).odds n = b := by
    rw [States.count_ratio]
    change (states b (n+1):ℝ)/(states b n:ℝ) = _
    have u : 0 < (b:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a
    rw [count,count,pow_succ,Nat.cast_mul]
    have h := nonempty a n
    rw [count] at h
    field_simp
  refine ⟨x,?_,v,by rw [States.net_eq,v]⟩
  rw [States.odds,x] at v
  rw [← v,one_div,one_div,inv_inv]

end
end Theory.EventGeometry.Entropy.Register
