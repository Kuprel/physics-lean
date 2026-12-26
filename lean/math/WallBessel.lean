import Mathlib
import math.Irreducible

/-!
# The positive overlaps of disjoint odd detectors

Write b for their common cost. A quadratic estimate on nonnegative
weighted sums gives a Bessel bound for the positive parts of the
overlaps. Negative overlaps need no sign assumption.
-/
namespace Theory.WallBessel
noncomputable section
set_option autoImplicit false

open Finset

def pos (x : ℝ) := max x 0

theorem pos_nonneg (x : ℝ) : 0 ≤ pos x := le_max_right _ _
theorem le_pos (x : ℝ) : x ≤ pos x := le_max_left _ _

theorem pos_mul (x : ℝ) : pos x * x = (pos x)^2 := by
  unfold pos
  cases le_total x 0 with
  | inl h => simp [max_eq_right h]
  | inr h => rw [max_eq_left h,sq]

theorem optimize {b V S : ℝ} (p : 0 ≤ b)
    (a : ∀ c : ℝ, 0 ≤ c → 4*(c*S) ≤ 4*V + c^2*b*S) : S ≤ b*V := by
  rcases p.eq_or_lt with e|e
  · subst b
    simp only [mul_zero,zero_mul,add_zero] at a ⊢
    by_contra! h
    have u := a ((|V|+1)/S) (by positivity)
    rw [div_mul_cancel₀ _ h.ne'] at u
    linarith only [u,le_abs_self V]
  have u := a (2/b) (by positivity)
  field_simp at u
  linarith only [u]

variable {I : Type*} [Fintype I] {b V : ℝ}

theorem bessel (A : I → ℝ) (p : 0 ≤ b)
    (a : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) →
      4*(∑ i, c i*A i) ≤ 4*V + ∑ i, (c i)^2*b) :
    ∑ i, (pos (A i))^2 ≤ b*V := by
  refine optimize p ?_
  intro t h
  have g := a (fun i => t * pos (A i)) (fun _ => mul_nonneg h (pos_nonneg _))
  simp only [mul_assoc t,pos_mul,mul_pow,← mul_sum,← sum_mul] at g
  linarith only [g]

theorem pos_step {q : ℝ} (p : 0 ≤ q) (r : q ≤ 1) (x y : ℝ) :
    (1-q^2)*((pos x)^2 - (pos y)^2) ≤ (pos (x-q*y))^2 := by
  have k : pos x ≤ pos (x-q*y) + q*pos y := by
    refine max_le ?_ (add_nonneg (pos_nonneg _) (mul_nonneg p (pos_nonneg _)))
    linarith only [le_pos (x-q*y),mul_le_mul_of_nonneg_left (le_pos y) p]
  have h := pow_le_pow_left₀ (pos_nonneg _) k 2
  have w : 0 ≤ 1-q^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h w,
    sq_nonneg (q*pos (x-q*y)-(1-q^2)*pos y)]

end
end Theory.WallBessel
