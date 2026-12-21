import math.LoopLogControl

/-!
# Controlling a rectangle by its center and four corners

For a separately convex function four upper bounds and one lower
bound suffice. At a given site the opposite site through the center
also belongs to the interval. Applying the supporting line to both
sites gives the lower bound on each one.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open StepIntervals

def reach (x r j : ℕ) : Prop := x ≤ j+r ∧ j ≤ x+r

structure Fits (L x r : ℕ) : Prop where
  left : r ≤ x
  right : x+r ≤ L

structure Surface (L : ℕ) (f : ℕ → ℕ → ℝ) : Prop where
  row : ∀ j, j ≤ L → Regular L (fun i => f i j)
  col : ∀ i, i ≤ L → Regular L (f i)

structure Corners (f : ℕ → ℕ → ℝ) (x y a b : ℕ) (B : ℝ) : Prop where
  center : -B ≤ f x y
  ll : f (x-a) (y-b) ≤ B
  lr : f (x-a) (y+b) ≤ B
  rl : f (x+a) (y-b) ≤ B
  rr : f (x+a) (y+b) ≤ B

variable {L x y a b i j : ℕ} {B : ℝ} {v : ℕ → ℝ} {f : ℕ → ℕ → ℝ}

theorem edge_bound (d : Rising L v) (p : Fits L x a)
    (l : v (x-a) ≤ B) (r : v (x+a) ≤ B) (u : reach x a i) : v i ≤ B := by
  rcases u.2.eq_or_lt with h|h
  · rwa [h]
  have e : x-a ≤ i := Nat.sub_le_iff_le_add.mpr u.1
  have w : i+1 ≤ L := h.trans_le p.right
  rcases le_total 0 (step 1 v i) with s|s
  · have t := (d.support w (x+a) p.right).trans r
    have z : (i:ℝ) ≤ ((x+a:ℕ):ℝ) := by exact_mod_cast h.le
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr z) s)).trans t
  have t := (d.support w (x-a) (e.trans (by omega))).trans l
  have z : ((x-a:ℕ):ℝ) ≤ (i:ℝ) := by exact_mod_cast e
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr z) s)).trans t

theorem reflected_bound (d : Rising L v) (p : Fits L x a)
    (l : v (x-a) ≤ B) (r : v (x+a) ≤ B) (u : reach x a i) :
    2*v x - B ≤ v i := by
  obtain ⟨z,w⟩ := p
  obtain ⟨s,t⟩ := u
  by_cases k : a = 0
  · rw [k,Nat.add_zero] at r
    rw [show i = x by omega]
    linarith
  have m := edge_bound d ⟨z,w⟩ l r (i := 2*x-i) ⟨by omega,by omega⟩
  have r₁ := d.support (n := x) (by omega) i (by omega)
  have r₂ := d.support (n := x) (by omega) (2*x-i) (by omega)
  unfold tangent at r₁ r₂
  rw [Nat.cast_sub (by omega : i ≤ 2*x)] at r₂
  push_cast at r₂
  linarith only [m,r₁,r₂]

theorem Surface.window (d : Surface L f) (p : Fits L x a) (q : Fits L y b)
    (c : Corners f x y a b B) (u : reach x a i) (v : reach y b j) :
    |f i j| ≤ 7*B := by
  have z := p.right
  have w := q.right
  have l := edge_bound (d.col (x-a) (by omega)).rising q c.ll c.lr v
  have r := edge_bound (d.col (x+a) z).rising q c.rl c.rr v
  have s : reach x a x := ⟨by omega,by omega⟩
  have t := edge_bound (d.row (y-b) (by omega)).rising p c.ll c.rl s
  have h := edge_bound (d.row (y+b) w).rising p c.lr c.rr s
  have e := reflected_bound (d.col x (by omega)).rising q t h v
  have g := (d.row j (v.2.trans w)).rising
  have m := reflected_bound g p l r u
  have n := edge_bound g p l r u
  have n₀ := edge_bound (d.col x (by omega)).rising q t h (i := y) ⟨by omega,by omega⟩
  exact abs_le.mpr ⟨by linarith only [m,e,c.center],by linarith only [n,n₀,c.center]⟩

end
end Theory.LoopBounds
