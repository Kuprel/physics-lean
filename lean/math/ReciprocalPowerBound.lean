import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-sided linear approximation for powers of a reciprocal

If B = A (1+t), with both A and B in the unit interval, each
successive power adds a nonnegative multiple of the same t².
-/
namespace Theory.ReciprocalPower
noncomputable section
set_option autoImplicit false

def coefficient (r : ℕ) : ℝ := r * ((r:ℝ)+1) / 2

theorem coefficient_nonneg (r : ℕ) : 0 ≤ coefficient r := by unfold coefficient; positivity

def remainder (r : ℕ) (a b t : ℝ) := a^r - b^r + (r:ℝ) * b^r * t

theorem step (r : ℕ) {a b t : ℝ} (e : b = a*(1+t)) :
    remainder (r+1) a b t =
      a * remainder r a b t + ((r:ℝ)+1) * b^r * a * t^2 := by
  rw [remainder,remainder,pow_succ,pow_succ,Nat.cast_succ]
  linear_combination ((r:ℝ)*t + t - 1) * b^r * e

theorem bound (r : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (ua : a ≤ 1)
    (hb : 0 ≤ b) (ub : b ≤ 1) (e : b = a*(1+t)) :
    0 ≤ remainder r a b t ∧ remainder r a b t ≤ coefficient r * t^2 := by
  induction r with
  | zero => simp [remainder,coefficient]
  | succ r ih =>
    rw [step _ e]
    have h : ((r:ℝ)+1) * b^r * a ≤ r+1 := by
      exact (mul_le_of_le_one_right (by positivity) ua).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb ub))
    refine ⟨add_nonneg (mul_nonneg ha ih.1) (by positivity),?_⟩
    refine (add_le_add ((mul_le_of_le_one_left ih.1 ua).trans ih.2)
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))).trans ?_
    rw [coefficient,coefficient,Nat.cast_succ]
    exact le_of_eq (by ring)

end
end Theory.ReciprocalPower
