import math.LoopScale

/-!
# Removing all perimeter normalizations

Only two upper bounds on products of opposite corners relative to
the center are needed. Subtract the center value and choose slopes
that give equal values on each opposite pair. Neither the conclusion
nor the hypotheses depend on affine counterterms.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open StepIntervals Real

def diagonal (f : ℕ → ℕ → ℝ) (x y a b : ℕ) (B : ℝ) :=
  f (x-a) (y-b) + f (x+a) (y+b) - 2*f x y ≤ 2*B ∧
  f (x-a) (y+b) + f (x+a) (y-b) - 2*f x y ≤ 2*B

def adjust (f : ℕ → ℕ → ℝ) (x y : ℕ) (u w : ℝ) (i j : ℕ) :=
  f i j - f x y + u*((i:ℝ)-x) + w*((j:ℝ)-y)

variable {L x y a b r h k : ℕ} {B : ℝ} {f : ℕ → ℕ → ℝ}

theorem Surface.adjusted (s : Surface L f) (x y : ℕ) (u w : ℝ) :
    Surface L (adjust f x y u w) := by
  constructor
  · intro j t
    have z : (fun i => adjust f x y u w i j) =
        fun i => f i j + (-f x y-u*x+w*((j:ℝ)-y)+u*i) := by
      funext i
      unfold adjust
      ring
    rw [z]
    exact (s.row j t).shift _ _
  intro i t
  have z : adjust f x y u w i = fun j => f i j + (-f x y+u*((i:ℝ)-x)-w*y+w*j) := by
    funext j
    unfold adjust
    ring
  rw [z]
  exact (s.col i t).shift _ _

theorem reading_adjust (f : ℕ → ℕ → ℝ) (D x y r k : ℕ) (u w : ℝ) :
    reading (adjust f x y u w) D x y r k = reading f D x y r k := by
  unfold reading mixed secant adjust
  ring

theorem can_balance (s : a ≤ x) (t : b ≤ y) (p : 0 < a) (q : 0 < b) (z : 0 ≤ B)
    (c : diagonal f x y a b B) :
    ∃ u w, Corners (adjust f x y u w) x y a b B := by
  let l := f (x-a) (y-b)
  let m := f (x-a) (y+b)
  let n := f (x+a) (y-b)
  let o := f (x+a) (y+b)
  let u := ((l-o)+(m-n))/4/a
  let w := ((l-o)-(m-n))/4/b
  have e : u*a = ((l-o)+(m-n))/4 := div_mul_cancel₀ _ (by positivity)
  have g : w*b = ((l-o)-(m-n))/4 := div_mul_cancel₀ _ (by positivity)
  unfold l m n o at e g
  refine ⟨u,w,?_⟩
  constructor
  · simpa [adjust] using (neg_nonpos.mpr z)
  all_goals
    unfold adjust
    push_cast [Nat.cast_sub s,Nat.cast_sub t]
    linarith only [e,g,c.1,c.2]

theorem Surface.force_error (s : Surface L f)
    (a : Fits L x (6*h)) (b : Fits L y (6*(r*h))) (p : 0 < h) (q : 0 < r) (t : k ≤ h)
    (z : 0 ≤ B) (c : diagonal f x y (6*h) (6*(r*h)) B) (D : ℕ) :
    |reading f D x y r k - reading f D x y r 0| ≤
      48*exp (28*B) * ((D:ℝ)^2/(r*(h:ℝ)^2)) * (k/(h:ℝ)) := by
  obtain ⟨u,w,e⟩ := can_balance a.left b.left (by positivity) (by positivity) z c
  have m := (s.adjusted x y u w).comparison a b p q t e D
  rwa [reading_adjust,reading_adjust] at m

end
end Theory.LoopBounds
