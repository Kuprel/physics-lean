import math.BoostAxis

/-!
# Preservation of the forward light cone

Use the Minkowski square and the sign of the transformed time
coordinate. Both directions follow by reversing rapidity.
-/
namespace Theory.BoostAxis
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

def square (x : V) := x 3 ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

def future (x : V) := 0 ≤ square x ∧ 0 ≤ x 3

theorem invariant (s : ℝ) (x : V) : square (B s x) = square x := by
  simp only [square,first,second,third,last]
  linear_combination (x 3^2 - x 0^2) * Real.cosh_sq_sub_sinh_sq s

theorem hyperbolic (s : ℝ) : |sinh s| < cosh s := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (cosh_pos _).le,sq_abs]
  linarith only [Real.cosh_sq_sub_sinh_sq s]

theorem bound {x : V} (h : future x) : |x 0| ≤ x 3 := by
  rw [← sq_le_sq₀ (abs_nonneg _) h.2,sq_abs]
  have k := h.1
  unfold square at k
  linarith only [sq_nonneg (x 1),sq_nonneg (x 2),k]

theorem forward (s : ℝ) {x : V} (h : future x) : future (B s x) := by
  refine ⟨(invariant s x).symm ▸ h.1,?_⟩
  rw [last]
  have z : |sinh s * x 0| ≤ cosh s * x 3 := by
    rw [abs_mul]
    exact mul_le_mul (hyperbolic s).le (bound h) (abs_nonneg _) (cosh_pos _).le
  linarith only [neg_le_abs (sinh s * x 0),z]

theorem future_iff (s : ℝ) (x : V) : future (B s x) ↔ future x := by
  refine ⟨fun h => ?_,forward s⟩
  have q := forward (-s) h
  change future ((B (-s) * B s) x) at q
  rw [← B_add,neg_add_cancel,B_zero] at q
  exact q

end
end Theory.BoostAxis
