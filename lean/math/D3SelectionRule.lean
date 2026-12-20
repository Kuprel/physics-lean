import math.D3ProbeLimit

/-!
# When the normalized coefficient vanishes

Even the two cases at the lower edge are decided by the formula.
A vacuum final state is allowed. A residual charge of one gives
zero because its projected column vanishes.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false

variable {N k q : ℕ}

theorem survival_positive (h : k ≤ N) (d : k ≠ 1) : 0 < retained N k := by
  by_cases z : k = 0
  · subst k
    simp [retained,term]
  exact lt_trans (by norm_num) (third (by omega) h)

theorem strength_pos (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) (v : k-q ≠ 1) :
    0 < strength N k q := by
  have a := positive_dressing u N
  have b := light_pos u (d.trans h)
  have c := survival_positive h (by omega)
  have e := survival_positive (show k-q ≤ N by omega) v
  have f : 0 < ((N-k+1).ascFactorial q:ℝ) := by exact_mod_cast Nat.ascFactorial_pos _ _
  unfold strength
  positivity

theorem extinguished (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    extremal N k q = 0 ↔ k-q = 1 := by
  rw [normalized_three_point h d u]
  by_cases t : k-q = 1
  · simp [strength,t,one_removed (by omega : 0 < N)]
  have a := strength_pos h d u t
  have b := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a).ne'
  simp [b,t]

theorem squared (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    ‖extremal N k q‖^2 = strength N k q := by
  let : NeZero N := ⟨by omega⟩
  rw [factor_phase h d (by omega),norm_mul,norm_neg,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,size_squared h d]

end
end Theory.Giant.Sea
