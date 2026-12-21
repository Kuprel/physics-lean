import math.CenteredSlopes

/-!
# A comparison across scales for mixed differences

Take a centered rectangle with side lengths 2k+1 and 2rk+1.
At each step first enlarge its long side by 2r, then enlarge the
other by two. The division by the other side at each step keeps
the total error linear in k, including for long thin rectangles.
-/
namespace Theory.StepIntervals
noncomputable section
set_option autoImplicit false

def mixed (f : ℕ → ℕ → ℝ) (x y a b : ℕ) :=
  (secant (fun i => f i (y-b)) x a - secant (fun i => f i (y+b+1)) x a) /
    (2*(b:ℝ)+1)

theorem swap_mixed (f : ℕ → ℕ → ℝ) (x y a b : ℕ) :
    mixed f x y a b = mixed (fun i j => f j i) y x b a := by
  unfold mixed secant
  ring

variable {f : ℕ → ℕ → ℝ} {x y a b d k r : ℕ} {H K : ℝ}

theorem mixed_change (h : d ≤ a)
    (p : Bends (fun i => f i (y-b)) x a H)
    (q : Bends (fun i => f i (y+b+1)) x a H) :
    |mixed f x y a b - mixed f x y d b| ≤ ((a:ℝ)-d)*4*a*H/(2*(b:ℝ)+1) := by
  unfold mixed
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*b+1)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have u := abs_le.mp (p.move h)
  have v := abs_le.mp (q.move h)
  exact abs_le.mpr ⟨by linarith only [u,v],by linarith only [u,v]⟩

structure GridBend (f : ℕ → ℕ → ℝ) (x y a b : ℕ) (H K : ℝ) : Prop where
  row : ∀ j, y ≤ j+b → j ≤ y+b+1 → Bends (fun i => f i j) x a H
  col : ∀ i, x ≤ i+a → i ≤ x+a+1 → Bends (f i) y b K

theorem GridBend.less (g : GridBend f x y a b H K) {c : ℕ} (s : k ≤ a) (t : c ≤ b) :
    GridBend f x y k c H K :=
  ⟨fun j u v => (g.row j (by omega) (by omega)).less s,
    fun i u v => (g.col i (by omega) (by omega)).less t⟩

theorem GridBend.next (g : GridBend f x y (k+1) (r*(k+1)) H K) (p : 0 < r) :
    |mixed f x y (k+1) (r*(k+1)) - mixed f x y k (r*k)| ≤
      2*H/r + 4*(r:ℝ)^2*K := by
  have s : 0 < (r:ℝ) := by exact_mod_cast p
  have a := g.row (y-r*(k+1)) (by omega) (by omega)
  have b := g.row (y+r*(k+1)+1) (by omega) le_rfl
  have c := g.col (x-k) (by omega) (by omega)
  have d := g.col (x+k+1) (by omega) (by omega)
  have hu := a.2.1
  have kv := c.2.1
  apply (abs_sub_le _ (mixed f x y k (r*(k+1))) _).trans
  apply add_le_add
  · apply (mixed_change (Nat.le_succ k) a b).trans
    rw [div_le_div_iff₀ (by positivity) s]
    push_cast
    linarith only [hu]
  rw [swap_mixed,swap_mixed f x y k (r*k)]
  refine (mixed_change (Nat.mul_le_mul_left r (Nat.le_succ k)) c d).trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg (sq_nonneg (r:ℝ)) kv)]

theorem GridBend.scales (g : GridBend f x y k (r*k) H K) (p : 0 < r) :
    |mixed f x y k (r*k) - mixed f x y 0 0| ≤ (k:ℝ)*(2*H/r + 4*(r:ℝ)^2*K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have b := ih (g.less (Nat.le_succ _) (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    refine (abs_sub_le _ (mixed f x y k (r*k)) _).trans ((add_le_add (g.next p) b).trans_eq ?_)
    push_cast
    ring

end
end Theory.StepIntervals
