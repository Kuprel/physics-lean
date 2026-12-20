import math.D3SmallCharges

/-!
# The reversal of the order-two powers starts at rank 26

After positive common factors are removed, the comparison has
the sign of one polynomial of degree five. Translating by 26
makes every coefficient positive.
-/
namespace Theory.Giant.Sea.SmallCharge
noncomputable section
set_option autoImplicit false

def difference (x : ℝ) := (x-5)*four x*five x - (x-3)*three x*six x

def test (x : ℝ) := 8*x^5 - 182*x^4 - 569*x^3 - 919*x^2 - 858*x - 360

theorem reduction {x : ℝ} (h : 0 < x) :
    difference x = (x+1)^2 * (x+2) * test x / (540*x^7) := by
  rw [difference,three,four,five,six,test]
  field_simp
  ring

theorem high {x : ℝ} (h : 26 ≤ x) : 0 < test x := by
  have v := sub_nonneg.mpr h
  rw [show test x = 1236720 + 4281134*(x-26) + 622587*(x-26)^2 +
    34583*(x-26)^3 + 858*(x-26)^4 + 8*(x-26)^5 by rw [test]; ring]
  positivity

theorem low {x : ℝ} (n : 0 < x) (h : x ≤ 25) : test x < 0 := by
  have v : x * (8*x - 182) ≤ 450 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) n.le]
  have d : 0 < x^3 * (569 - x * (8*x-182)) + 919*x^2 + 858*x + 360 := by
    have : 0 < 569 - x * (8*x-182) := by linarith
    positivity
  rw [test]
  linarith

variable {N : ℕ}

theorem signs (h : 6 ≤ N) :
    (0 < difference N ↔ 26 ≤ N) ∧ (difference N < 0 ↔ N ≤ 25) := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [reduction n]
  rcases le_or_gt 26 N with d|d
  · have a := high (show (26:ℝ) ≤ N by exact_mod_cast d)
    have e : 0 < ((N:ℝ)+1)^2 * (N+2:ℝ) * test N / (540*N^7) := by positivity
    exact ⟨iff_of_true e d,iff_of_false e.not_gt (by omega)⟩
  have a := low n (by exact_mod_cast (show N ≤ 25 by omega))
  have e : ((N:ℝ)+1)^2 * (N+2:ℝ) * test N / (540*N^7) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) a) (by positivity)
  exact ⟨iff_of_false e.not_gt d.not_ge,iff_of_true e (by omega)⟩

end
end Theory.Giant.Sea.SmallCharge
