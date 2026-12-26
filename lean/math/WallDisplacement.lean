import Mathlib
import math.Irreducible

/-!
# Detecting a change between two translates of a slab

A detector with nonpositive correlations between its copies cannot
maintain a large positive overlap throughout the array. The resulting
difference test is quadratic in the detector amplitude. A pair of
reflections recovers an odd test from such a difference.
-/
namespace Theory.WallDisplacement
noncomputable section
set_option autoImplicit false

variable {V A ε : ℝ} {N : ℕ}

/-- The norm of the detector is A. The full score is V.
The hypothesis on the sum is the Bessel bound for these copies. -/
theorem drop (a : ℕ → ℝ) (p : 0 < V) (e : 0 ≤ A) (n : 4 ≤ (N:ℝ)*ε)
    (v : ε*V ≤ 2*a 0 - A)
    (s : 4 * ∑ i : Fin N, a i ≤ 4*V + (N:ℝ)*A) :
    ∃ i : Fin N, 0 < i.val ∧ ε/4*V ≤ 2*(a 0 - a i)/2 - A/4 := by
  have np : 0 < N := Nat.pos_of_ne_zero fun z => by norm_num [z] at n
  let : NeZero N := ⟨np.ne'⟩
  have af : ∃ i : Fin N, 4*a i ≤ ε*V + A := by
    by_contra! r
    have d := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin N))
      (fun i _ => r i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at d
    linarith only [d,s,mul_le_mul_of_nonneg_right n p.le]
  obtain ⟨i,d⟩ := af
  by_cases m : i.val = 0
  · rw [m] at d
    have t : 0 < ε := pos_of_mul_pos_right (by linarith : 0 < N*ε) (Nat.cast_nonneg _)
    exfalso
    linarith only [v,d,e,mul_pos t p]
  exact ⟨i,Nat.pos_of_ne_zero m,by linarith only [d,v]⟩

theorem split {v z a b : ℝ} (s : v ≤ 2*z - A)
    (d : z = 2*(a-b)) :
    v/16 ≤ 2*(a/4)-A/16 ∨ v/16 ≤ 2*(-b/4)-A/16 := by
  by_contra! k
  linarith

end
end Theory.WallDisplacement
