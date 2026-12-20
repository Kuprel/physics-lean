import math.D3SelectionRule

/-!
# Exact retained fractions for small incoming and outgoing charges

Keeping the charge fixed gives a useful test near the rim. These
four values determine the order-two transitions at charges five
and six.
-/
namespace Theory.Giant.Sea.SmallCharge
noncomputable section
set_option autoImplicit false

variable {N : ℕ}

def three (x : ℝ) := (2*x^2 + 6*x + 4) / (6*x^2)
def four (x : ℝ) := (9*x^3 + 30*x^2 + 39*x + 18) / (24*x^3)
def five (x : ℝ) := (44*x^4 + 200*x^3 + 340*x^2 + 280*x + 96) / (120*x^4)
def six (x : ℝ) :=
  (265*x^5 + 1455*x^4 + 3265*x^3 + 3705*x^2 + 2230*x + 600) / (720*x^5)

theorem at_three (h : 3 ≤ N) : retained N 3 = three N := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  norm_num [three,retained,term,Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial,Nat.cast_sub h]
  field_simp
  ring

theorem at_four (h : 4 ≤ N) : retained N 4 = four N := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  norm_num [four,retained,term,Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial,Nat.cast_sub h]
  field_simp
  ring

theorem at_five (h : 5 ≤ N) : retained N 5 = five N := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  norm_num [five,retained,term,Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial,Nat.cast_sub h]
  field_simp
  ring

theorem at_six (h : 6 ≤ N) : retained N 6 = six N := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  norm_num [six,retained,term,Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial,Nat.cast_sub h]
  field_simp
  ring

end
end Theory.Giant.Sea.SmallCharge
