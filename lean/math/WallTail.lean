import math.WallTailPolynomial
import math.WallTriplet

/-!
# A test with a positive value at every sufficiently large distance

For the Gaussian times polynomial tail, the equilibrium weight in
the three-point comparison is the ratio of successive magnitudes.
The exponential factor gives a strict margin proportional to the
square of the spacing.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def size (s : ℝ) := tail s * envelope s
def weight (s h : ℝ) := size (s+h) / size s

variable {s h : ℝ}

theorem size_pos (p : 4 ≤ s) : 0 < size s := mul_pos (tail_pos p) (exp_pos _)

theorem squeezed (s h : ℝ) :
    (1+h^2)*envelope s*envelope (s+(h+h)) ≤ envelope (s+h)^2 := by
  have m : 1+h^2 ≤ exp (h^2) := by rw [add_comm]; exact add_one_le_exp _
  unfold envelope
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right m (exp_pos _).le) (exp_pos _).le).trans_eq
  rw [sq (exp _),← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem tail_squeeze (p : 4 ≤ s) (q : 0 ≤ h) :
    (1+h^2)*size s*size (s+(h+h)) ≤ size (s+h)^2 := by
  have t : 0 ≤ (1+h^2)*envelope s*envelope (s+(h+h)) :=
    mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (exp_pos _).le
  have u := mul_le_mul (midpoint p q) (squeezed s h) t (sq_nonneg _)
  unfold size
  rw [mul_pow]
  apply le_trans _ u
  exact le_of_eq (by ring)

theorem test_gain (p : 4 ≤ s) (q : 0 ≤ h) :
    h^2*size (s+(h+h)) ≤ test s h (weight s h) := by
  have a := size_pos p
  have e : ∀ x, signal x = -size x := by intro x; simp [size,tail,signal]
  unfold test form weight
  rw [e,e,e]
  field_simp
  have t := tail_squeeze p q
  rw [show h+h=h*(1+1) by ring] at t
  linarith only [t]

theorem weight_small (p : 4 ≤ s) : 0 < weight s (1/s) ∧ weight s (1/s) ≤ 1 := by
  have c : 0 < s := by linarith
  have j := size_pos p
  have k := size_pos (show 4 ≤ s+1/s by linarith [one_div_pos.mpr c])
  refine ⟨div_pos k j,(div_le_one j).mpr ?_⟩
  have v : 5/2*envelope (s+1/s) ≤ envelope s := by
    unfold envelope
    refine (mul_le_mul_of_nonneg_right (by linarith [exp_one_gt_d9] : 5/2 ≤ exp 1)
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    field_simp
    nlinarith
  have t := mul_le_mul_of_nonneg_right (tail_growth p) (exp_pos (-(s+1/s)^2/2)).le
  unfold size envelope
  apply t.trans
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left v (tail_pos p).le

end
end Theory.WallGradient
