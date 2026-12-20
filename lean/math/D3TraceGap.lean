import math.D3TraceShare
import math.D3Scaling

/-!
# Strict separation at charge four and above

The alternating lower bound on the projected weight contains two
factors from the lower endpoint of the reciprocal factorial sum.
Cancel both before bounding the remaining product.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false

variable {N k : ℕ}

private theorem polynomial_bound (d : 4 ≤ k) (h : k ≤ N) :
    (N-k+1)*(N-k+2)+3*N*(k-1) < (N+1)*(N+2+(k-3)*k) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le d
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,show 4+q-1 = q+3 by omega, show 4+q-3 = q+1 by omega]
  apply Nat.lt_of_succ_le
  exact Nat.le.intro (k := p*(q^2+4*q+3)+q^3+8*q^2+19*q+11) (by rw [Nat.succ_eq_add_one]; ring)

private theorem two_factors (b k : ℕ) (d : 4 ≤ k) :
    b.ascFactorial (k-1) = b*(b+1)*(b+2).ascFactorial (k-3) := by
  rw [show k-1 = 2+(k-3) by omega, ← Nat.ascFactorial_mul_ascFactorial]
  simp [Nat.ascFactorial_succ,mul_comm]

theorem strict_products (d : 4 ≤ k) (h : k ≤ N) :
    (N-k+1).ascFactorial (k-1) * ((N-k+1)*(N-k+2)+3*N*(k-1)) <
      (N+1).ascFactorial (k-1) * ((N-k+1)*(N-k+2)) := by
  have t := compare_products (N := N+2) (k := k) (r := k-3) (by omega) (by omega)
  rw [show N+2-k+1 = N-k+1+2 by omega] at t
  rw [two_factors _ _ d,two_factors (N+1) _ d,mul_assoc,
    mul_comm _ ((N-k+1)*(N-k+2))]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  calc
    _ < (N-k+1+2).ascFactorial (k-3) * ((N+1)*(N+2+(k-3)*k)) :=
      Nat.mul_lt_mul_of_pos_left (polynomial_bound d h) (Nat.ascFactorial_pos _ _)
    _ = (N+1) * ((N-k+1+2).ascFactorial (k-3) * (N+2+(k-3)*k)) := by ring
    _ ≤ (N+1) * ((N+2+1).ascFactorial (k-3) * (N+2)) := Nat.mul_le_mul_left _ t
    _ = _ := by ring

theorem share_relation (d : 1 < k) (h : k ≤ N) :
    0 < 1 - remainder N k ∧ share N k * (1 - remainder N k) = ((k:ℝ)-1)/N := by
  have g : 0 < k := by omega
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have p : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast d)
  have b : 0 < ((N.descFactorial k:ℝ) * MatrixOscillator.Slater.mass N k) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr h)
      (MatrixOscillator.Slater.mass_pos (by omega) g)
  have z := telescoped g h
  constructor
  · exact pos_of_mul_pos_right (z ▸ mul_pos p b : 0 < (N:ℝ) * (1-remainder N k)) n.le
  rw [share,div_mul_eq_mul_div,one_mul,div_eq_div_iff b.ne' n.ne',z,mul_comm]

theorem share_strict (d : 4 ≤ k) (h : k ≤ N) : share N k < retained N k := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have t : remainder N k * (((N-k+1:ℕ):ℝ)*((N-k+2:ℕ):ℝ)+3*N*((k:ℝ)-1)) <
      ((N-k+1:ℕ):ℝ)*((N-k+2:ℕ):ℝ) := by
    rw [remainder,div_mul_eq_mul_div,div_lt_iff₀ (by exact_mod_cast Nat.ascFactorial_pos N (k-1)),
      mul_comm _ ((↑((N+1).ascFactorial (k-1))):ℝ),
      ← show ((k-1:ℕ):ℝ) = (k:ℝ)-1 by rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]]
    exact_mod_cast strict_products d h
  have e : 1 - term N k 1 = ((k:ℝ)-1)/N := by
    rw [one_step,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
    field_simp
    ring
  have u : term N k 2 = ((N-k+1:ℕ):ℝ)*((N-k+2:ℕ):ℝ)/(2*N^2) := by
    norm_num [term,Nat.ascFactorial_succ,Nat.factorial]
    ring
  apply lt_of_lt_of_le _ (first_three (by omega) h)
  obtain ⟨p,w⟩ := share_relation (by omega) h
  apply lt_of_mul_lt_mul_right _ p.le
  rw [w,e,u]
  field_simp
  linarith only [t]

theorem share_two (h : 2 ≤ N) : share N 2 = retained N 2 := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨p,w⟩ := share_relation (by decide) h
  apply mul_right_cancel₀ p.ne'
  rw [w]
  norm_num [retained,Finset.sum_range_succ,term,remainder,Nat.ascFactorial_succ,
    Nat.factorial,Nat.cast_sub h]
  field_simp
  ring

theorem share_three (h : 3 ≤ N) : share N 3 = retained N 3 := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨p,w⟩ := share_relation (by decide) h
  apply mul_right_cancel₀ p.ne'
  rw [w]
  norm_num [retained,Finset.sum_range_succ,term,remainder,Nat.ascFactorial_succ,
    Nat.factorial,Nat.cast_sub h]
  field_simp
  ring

theorem share_eq_iff (d : 2 ≤ k) (h : k ≤ N) :
    share N k = retained N k ↔ k = 2 ∨ k = 3 := by
  constructor
  · intro eq
    by_contra u
    exact (share_strict (by omega) h).ne eq
  rintro (rfl|rfl)
  · exact share_two h
  · exact share_three h

end
end Theory.Giant.Sea
