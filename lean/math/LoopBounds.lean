import Mathlib
import math.Irreducible

/-!
# From two reflection inequalities to a lower bound on every rectangle

The site cut compares even endpoints. The link cut compares odd
endpoints. Interleaving them gives one-step log convexity, including
the step from length zero. Only the single plaquette needs a strict
lower bound. No lower bound on any larger loop is assumed.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

def ConvexSteps (L : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ n, n+2 ≤ L → v (n+1)^2 ≤ v n * v (n+2)

variable {L n : ℕ} {v : ℕ → ℝ}

theorem interleave
    (even : ∀ k, 2*k+2 ≤ L → v (2*k+1)^2 ≤ v (2*k) * v (2*k+2))
    (odd : ∀ k, 2*k+3 ≤ L → v (2*k+2)^2 ≤ v (2*k+1) * v (2*k+3)) :
    ConvexSteps L v := by
  intro n h
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [← two_mul] at h ⊢
    exact even k h
  exact odd k h

theorem next_of_quadratic {a b c : ℝ} (p : 0 < a) (h : ∀ r : ℝ, 0 ≤ a*r^2 - 2*b*r + c) :
    b^2 ≤ a*c := by
  have u := h (b/a)
  field_simp at u
  linarith only [u]

theorem square_of_quadratic {a b c : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + c*y^2) : b^2 ≤ a*c := by
  have p : 0 ≤ a := by simpa using h 1 0
  rcases p.eq_or_lt with z|q
  · subst a
    by_contra! e
    have s : 0 < b^2 := by simpa using e
    have u := h (-(c+1)/(2*b)) 1
    have t : b ≠ 0 := by intro t; simp [t] at s
    rw [show 2*b * (-(c+1)/(2*b)) = -(c+1) by field_simp] at u
    linarith
  apply next_of_quadratic q
  intro r
  linarith only [h r (-1)]

theorem ConvexSteps.growth (h : ConvexSteps L v) (u : v 0 = 1) (b : 0 < v 1)
    (r : n+1 ≤ L) : 0 < v n ∧ v 1*v n ≤ v (n+1) := by
  induction n with
  | zero => simp [u]
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have t := lt_of_lt_of_le (mul_pos b p) q
    refine ⟨t,le_of_mul_le_mul_left ?_ p⟩
    calc
      v k * (v 1 * v (k+1)) = v 1 * v k * v (k+1) := by ring
      _ ≤ v (k+1)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right q t.le
      _ ≤ _ := h k r

theorem ConvexSteps.power (h : ConvexSteps L v) (u : v 0 = 1) (b : 0 < v 1)
    (r : n ≤ L) : v 1 ^ n ≤ v n := by
  induction n with
  | zero => simp [u]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) b.le).trans (h.growth u b r).2

theorem ConvexSteps.positive (h : ConvexSteps L v) (u : v 0 = 1) (b : 0 < v 1)
    (r : n ≤ L) : 0 < v n := (pow_pos b n).trans_le (h.power u b r)

theorem ConvexSteps.log (h : ConvexSteps L v) (u : v 0 = 1) (b : 0 < v 1)
    (r : n+2 ≤ L) :
    2*Real.log (v (n+1)) ≤ Real.log (v n) + Real.log (v (n+2)) := by
  have p := h.positive u b (show n ≤ L by omega)
  have q := h.positive u b (show n+1 ≤ L by omega)
  have s := h.positive u b r
  rw [← Real.log_mul p.ne' s.ne',← Nat.cast_ofNat (R := ℝ) (n := 2),← Real.log_pow]
  exact Real.log_le_log (by positivity) (h n r)

variable {W : ℕ → ℕ → ℝ} {r t : ℕ}

theorem area (a : ∀ i, W i 0 = 1) (b : ∀ j, W 0 j = 1)
    (c : ∀ i, ConvexSteps L (W i)) (d : ConvexSteps L (fun i => W i 1))
    (p : 0 < W 1 1) (x : r ≤ L) (y : t ≤ L) :
    0 < W 1 1 ^ (r*t) ∧ W 1 1 ^ (r*t) ≤ W r t := by
  have h : W 1 1 ^ r ≤ W r 1 := d.power (b 1) p x
  refine ⟨by positivity,?_⟩
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h _).trans
    ((c r).power (a r) ((pow_pos p r).trans_le h) y)

end
end Theory.LoopBounds
