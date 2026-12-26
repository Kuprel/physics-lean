import math.IdleReadings

/-!
# Which insertions reach a given partner?

The active pair starts at sites zero and one. Before the first append,
the second port is the last site. After that append, neither allowed
insertion moves it. This concerns the site permutations alone.
-/
namespace Theory.IdlePlacement
noncomputable section

variable {n j : ℕ} (slots : ℕ → Position)

/-- At width m + 1 the second port occupies this site. Only m ≥ 1
is used for a pair. -/
def partner : (m : ℕ) → Fin (m+1)
  | 0 => 0
  | 1 => 1
  | m+2 => order (m+1) (slots (m+1)) (partner (m+1)).castSucc

theorem partner_succ (hn : 1 ≤ n) :
    partner slots (n+1) = order n (slots n) (partner slots n).castSucc := by
  cases n with
  | zero => omega
  | succ => rfl

private theorem order_eq_iff (le : j ≤ n+1) (p : Position) (k : Fin (n+1)) :
    (order n p k.castSucc).val = j ↔ k.val = min n j ∧
      (n < j → p = .previous) ∧ (n = j → p = .last) := by
  cases p with
  | last =>
    simp only [order,Equiv.refl_apply,Fin.val_castSucc,reduceCtorEq,imp_false,
      implies_true,and_true]
    omega
  | previous =>
    by_cases h : k = Fin.last n
    · subst k
      simp only [order_mid,Fin.val_last,implies_true,reduceCtorEq,imp_false,true_and]
      omega
    have lt : k.val < n := by
      by_contra bad
      exact h (Fin.ext (by simp; omega))
    have e : order n .previous k.castSucc = k.castSucc :=
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne h) (Fin.castSucc_ne_last k)
    simp only [e,Fin.val_castSucc,implies_true,reduceCtorEq,imp_false,true_and]
    omega

/-- To reach site j, every earlier insertion must go before the
last site. If another insertion is needed at j, it must be an append.
All subsequent choices are free. -/
theorem partner_iff (hn : 1 ≤ n) (hj : 1 ≤ j) (le : j ≤ n) :
    (partner slots n).val = j ↔
      (∀ m, 1 ≤ m → m < j → slots m = .previous) ∧ (j < n → slots j = .last) := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    have : j = 1 := by omega
    subst j
    exact iff_of_true rfl ⟨fun _ _ _ => by omega,fun h => (lt_irrefl _ h).elim⟩
  | succ n hn ih =>
    rw [partner_succ slots hn,order_eq_iff le]
    by_cases h : j ≤ n
    · rw [min_eq_right h,ih hj h]
      grind
    have : j = n+1 := by omega
    subst j
    rw [min_eq_left (Nat.le_succ n),ih hn le_rfl]
    grind

/-- Carry any property of the active site along its successive
placements. Only the actual site reached at each width matters. -/
theorem along (hn : 1 ≤ n) (P : (m : ℕ) → Fin (m+1) → Prop) (base : P 1 1)
    (step : ∀ m, 1 ≤ m → m < n → P m (partner slots m) →
      P (m+1) (order m (slots m) (partner slots m).castSucc)) : P n (partner slots n) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    rw [partner_succ slots hn]
    exact step n hn (Nat.lt_succ_self n) (ih fun m hm h => step m hm (by omega))

/-- Append once the port has reached the requested site. This avoids
any further matching of the axes at consecutive sites. -/
def insertion (m target : ℕ) : Position :=
  if m < target then .previous else .last

theorem insertion_reaches (hn : 1 ≤ n) (k : Fin (n+1)) (hk : 0 ≠ k) :
    partner (fun m => insertion m k.val) n = k := by
  have pos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun e => hk (Fin.ext e.symm)
  exact Fin.ext ((partner_iff _ hn pos (Nat.le_of_lt_succ k.isLt)).mpr
    ⟨fun _ _ h => ite_eq_left h,fun _ => ite_eq_right (lt_irrefl _)⟩)

end
end Theory.IdlePlacement
