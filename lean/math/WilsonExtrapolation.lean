import math.WilsonHankel

/-!
# Backward extrapolation for mixed reflection-positive correlations

For a bounded sequence with nonnegative even differences, all
alternating differences are nonnegative. Positivity and telescope
sums then control high differences at a long separation. Expanding
a mixed moment by Pascal's rule trades a later interval of small
values for a bound at an earlier position.

The estimate is uniform over the whole class. It does not assume
an analytic continuation, a spectral representation or a gap.
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
noncomputable section
open Set Filter Topology

/-- Forward difference with the sign used for decreasing functions. -/
def dropAt (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | k+1, i => dropAt f k i - dropAt f k (i+1)

theorem drop_zero (f : ℕ → ℝ) (i : ℕ) : dropAt f 0 i = f i := rfl

theorem drop_succ (f : ℕ → ℝ) (k i : ℕ) :
    dropAt f (k+1) i = dropAt f k i - dropAt f k (i+1) := by rw [dropAt]

theorem drop_sub (f g : ℕ → ℝ) (k i : ℕ) :
    dropAt (fun j => f j - g j) k i = dropAt f k i - dropAt g k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [drop_succ,drop_succ f,drop_succ g,ih,ih]; ring

theorem drop_add (f g : ℕ → ℝ) (k i : ℕ) :
    dropAt (fun j => f j + g j) k i = dropAt f k i + dropAt g k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [drop_succ,drop_succ f,drop_succ g,ih,ih]; ring

theorem drop_abs {f : ℕ → ℝ} {M : ℝ} {i k : ℕ}
    (h : ∀ j, i ≤ j → j ≤ i+k → |f j| ≤ M) :
    |dropAt f k i| ≤ 2^k * M := by
  induction k generalizing i with
  | zero => simpa only [drop_zero,pow_zero,one_mul] using h i le_rfl le_rfl
  | succ k ih =>
    rw [drop_succ,pow_succ]
    apply (abs_sub _ _).trans
    exact (add_le_add (ih (i := i) (fun j u v => h j u (by omega)))
      (ih (i := i+1) (fun j u v => h j (by omega) (by omega)))).trans_eq (by ring)

/-- Complete monotonicity in discrete time. -/
def AllDrops (f : ℕ → ℝ) : Prop := ∀ k i, 0 ≤ dropAt f k i

theorem all_of_even {f : ℕ → ℝ} {M : ℝ} (b : ∀ i, |f i| ≤ M)
    (p : ∀ k i, 0 ≤ dropAt f (2*k) i) : AllDrops f := by
  have m (k : ℕ) : Antitone (dropAt f (2*k)) := by
    apply convex_sparse (A := 2^(2*k) * M)
    · intro i
      have t := p (k+1) i
      rw [Nat.mul_succ,drop_succ,drop_succ,drop_succ] at t
      linarith
    exact Eventually.frequently (Eventually.of_forall fun _ =>
      (le_abs_self _).trans (drop_abs fun j _ _ => b j))
  intro n i
  rcases Nat.even_or_odd n with ⟨k,e⟩|⟨k,e⟩
  · rw [e,← two_mul]
    exact p k i
  rw [e,drop_succ]
  exact sub_nonneg.mpr (m k (Nat.le_succ i))


variable {s f : ℕ → ℝ}

theorem AllDrops.later (u : AllDrops s) (k : ℕ) : Antitone (dropAt s k) := by
  apply antitone_nat_of_succ_le
  intro i
  have a := u (k+1) i
  rwa [drop_succ,sub_nonneg] at a

theorem AllDrops.higher (u : AllDrops s) (i : ℕ) : Antitone (fun k => dropAt s k i) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [drop_succ]
  exact sub_le_self _ (u _ _)

/-- Each extra difference gains a factor 1/m after m further steps. -/
theorem AllDrops.gain (u : AllDrops s) (m k i : ℕ) :
    m * dropAt s (k+1) (i+m) ≤ dropAt s k i - dropAt s k (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have b := u.later (k+1) (Nat.le_succ (i+m))
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [ih,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) m),
      drop_succ s k (i+m+1),drop_succ s k (i+m),b]

theorem AllDrops.deep (u : AllDrops s) {m : ℕ} (p : 0 < m) (k : ℕ) :
    dropAt s k (m*k) ≤ (1/(m:ℝ))^k * s 0 := by
  induction k with
  | zero => simp [drop_zero]
  | succ k ih =>
    have a := (u.gain m k (m*k)).trans ((sub_le_self _ (u k _)).trans ih)
    rw [Nat.mul_succ,pow_succ',mul_assoc,one_div,← div_eq_inv_mul]
    apply (le_div_iff₀' (by positivity)).mpr
    simpa only [one_div] using a

/-- A mixture and its two polarizations control every signed difference. -/
theorem majorant (p : AllDrops (fun j => s j + f j))
    (q : AllDrops (fun j => s j - f j)) :
    AllDrops s ∧ ∀ k i, |dropAt f k i| ≤ dropAt s k i := by
  have h (k i : ℕ) : |dropAt f k i| ≤ dropAt s k i := by
    have a := p k i
    have b := q k i
    rw [drop_add] at a
    rw [drop_sub] at b
    exact abs_le.mpr ⟨by linarith only [a],by linarith only [b]⟩
  exact ⟨fun k i => (abs_nonneg _).trans (h k i),h⟩


/-- Iterating Pascal's rule. The two coordinates count differences
and translations, respectively. -/
theorem expand_drop {n r : ℕ} {B : ℝ}
    (u : ∀ k i, k+i = n → |dropAt f k (r+i)| ≤ B) :
    |f r| ≤ 2^n * B := by
  have h (j k i : ℕ) (q : k+i+j = n) : |dropAt f k (r+i)| ≤ 2^j * B := by
    induction j generalizing i k with
    | zero => simpa using u k i q
    | succ j ih =>
      have a := ih (k+1) i (by omega)
      have b := ih k (i+1) (by omega)
      have d := abs_add_le (dropAt f (k+1) (r+i)) (dropAt f k (r+i+1))
      rw [drop_succ,sub_add_cancel] at d
      rw [pow_succ]
      exact d.trans ((add_le_add a b).trans_eq (by ring))
  exact h n 0 0 (by simp)

/-- Uniform backward estimate. The late readings are required only
between 9n and 10n. The error from the early data is exponentially small. -/
theorem backward_window (p : AllDrops (fun j => s j + f j))
    (q : AllDrops (fun j => s j - f j)) {M ε : ℝ} (h : s 0 ≤ M) (e : 0 ≤ ε)
    (n : ℕ) (v : ∀ j, 9*n ≤ j → j ≤ 10*n → |f j| ≤ ε) :
    |f (8*n)| ≤ (1/2:ℝ)^n * M + 16^n * ε := by
  obtain ⟨a,b⟩ := majorant p q
  have mp : 0 ≤ M := (a 0 0).trans h
  have u (k i : ℕ) (d : k+i = 2*n) :
      |dropAt f k (8*n+i)| ≤ (1/8:ℝ)^n * M + 2^(2*n) * ε := by
    by_cases g : n ≤ k
    · apply le_add_of_le_of_nonneg _ (by positivity)
      refine (b k _).trans ((a.higher _ g).trans ((a.later n (Nat.le_add_right _ i)).trans ?_))
      have t := a.deep (by decide : 0 < (8:ℕ)) n
      rw [Nat.cast_ofNat] at t
      exact t.trans (mul_le_mul_of_nonneg_left h (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      exact (drop_abs (fun j x y => v j (by omega) (by omega))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) e)
  apply (expand_drop u).trans_eq
  rw [mul_add,← mul_assoc,← mul_assoc,pow_mul,← mul_pow,← mul_pow]
  norm_num


theorem backward_geometric (p : AllDrops (fun j => s j + f j))
    (q : AllDrops (fun j => s j - f j)) {M K : ℝ} (h : s 0 ≤ M) (e : 0 ≤ K)
    (n : ℕ) (v : ∀ j, 9*n ≤ j → j ≤ 10*n → |f j| ≤ (1/32:ℝ)^n * K) :
    |f (8*n)| ≤ (1/2:ℝ)^n * (M + K) := by
  apply (backward_window p q h (by positivity) n v).trans_eq
  rw [mul_add,← mul_assoc,← mul_pow]
  norm_num

/-- Distance from the origin is measured in units of the observed
window. Rescaling the unit changes neither constant in the estimate. -/
theorem backward_shift {n : ℕ} {F : ℝ → ℝ} {d : ℝ} {M K : ℝ}
    (p : AllDrops (fun j => s j + F (((j:ℝ)-8*n) * d)))
    (q : AllDrops (fun j => s j - F (((j:ℝ)-8*n) * d)))
    (h : s 0 ≤ M) (e : 0 ≤ K) (u : 0 < d)
    (v : ∀ y : ℝ, n*d ≤ y → y ≤ 2*n*d → |F y| ≤ (1/32:ℝ)^n * K) :
    |F 0| ≤ (1/2:ℝ)^n * (M + K) := by
  have a := backward_geometric (f := fun j => F (((j:ℝ)-8*n) * d)) p q h e n
  rw [Nat.cast_mul,Nat.cast_ofNat,sub_self,zero_mul] at a
  apply a
  intro j x y
  have i : 9*(n:ℝ) ≤ j := by exact_mod_cast x
  have k : (j:ℝ) ≤ 10*n := by exact_mod_cast y
  exact v _ (mul_le_mul_of_nonneg_right (by linarith) u.le)
    (mul_le_mul_of_nonneg_right (by linarith) u.le)


end
end Theory.WilsonHankel
