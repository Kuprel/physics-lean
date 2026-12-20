import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Basic

/-!
# The radial norm of a projective wave

The squared radius x of the brane is uniformly distributed in the
normalized symplectic measure. The integral of the kth monomial's
density is a beta integral at positive integers.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex

theorem beta (j l : ℕ) :
    ((j+l+1).factorial:ℂ) *
      (∫ x in Ioo (0:ℝ) 1, (x:ℂ)^j * (1-x:ℂ)^l) =
        (j.factorial:ℂ) * (l.factorial:ℂ) := by
  have h (i : ℕ) : 0 < ((i:ℂ)+1).re := by simp; positivity
  have e := Gamma_mul_Gamma_eq_betaIntegral (h j) (h l)
  have q : (j:ℂ)+1+(l+1) = ↑(j+l+1:ℕ)+(1:ℂ) := by push_cast; ring
  rw [q,Gamma_nat_eq_factorial,Gamma_nat_eq_factorial,Gamma_nat_eq_factorial,betaIntegral,
    add_sub_cancel_right,add_sub_cancel_right] at e
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  simpa only [cpow_natCast] using e.symm

theorem beta_choose {N j : ℕ} (h : j ≤ N) :
    ((N:ℂ)+1) * (∫ x in Ioo (0:ℝ) 1, (x:ℂ)^j * (1-x:ℂ)^(N-j)) =
      (N.choose j:ℂ)⁻¹ := by
  have b := beta j (N-j)
  rw [Nat.add_sub_of_le h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at b
  have c : (N.choose j:ℂ) * j.factorial * (N-j).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have d : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have p : (N.choose j:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  apply mul_left_cancel₀ d
  rw [← mul_assoc,mul_comm (N.factorial:ℂ),b]
  rw [← c]
  field_simp

end
end Theory.Giant
