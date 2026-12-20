import math.MinorTrace

/-!
# Repeated trace contractions with a smaller column

The single derivative identity determines all powers of the diagonal
trace. Combining this with the centered trace calculation gives an
emission formula for every test polynomial.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock

variable {N k q : ℕ}

theorem repeated (h : k ≤ N) (d : q ≤ k) (f : Ring N) :
    pair (raw N k) (trace N ^ q * f) =
      ((N-k+1).ascFactorial q:ℂ) * pair (raw N (k-q)) f := by
  induction q generalizing k with
  | zero => simp
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ',mul_assoc,contract h,ih (by omega) (by omega),Nat.succ_sub_succ_eq_sub,
        show N-(k+1)+1 = N-k by omega,Nat.ascFactorial_succ,← Nat.succ_ascFactorial,
        Nat.cast_mul,mul_assoc]

theorem emission (h : k ≤ N) (d : q ≤ k) (f : Ring N) :
    pair (column N k) (probe N q * center N f) =
      sign N q * ((N-k+1).ascFactorial q:ℂ) * pair (column N (k-q)) (center N f) := by
  by_cases n : 0 < N
  · rw [column,probe,← map_mul,project_left n,map_mul,← probe,
      insert h,repeated h d,column,project_left n,mul_assoc]
  have e : k = 0 := by omega
  have v : q = 0 := by omega
  subst k
  subst q
  simp [sign,probe,pair,power,Matrix.trace_one,show N = 0 by omega]

theorem vacuum (N : ℕ) : pair (raw N 0) 1 = 1 := by
  let s : Entry N →₀ ℕ := 0
  have e : monomial s (1:ℂ) = (1:Ring N) := by simp [s]
  rw [raw_zero,pair]
  conv_lhs => lhs; rw [← e]
  rw [against_monomial]
  simp [weight,s]

theorem diagonal (h : k ≤ N) :
    pair (raw N k) (trace N ^ k) = N.descFactorial k := by
  have e := repeated h le_rfl 1
  rw [mul_one,Nat.sub_self,vacuum,mul_one,← Nat.add_descFactorial_eq_ascFactorial,
    Nat.sub_add_cancel h] at e
  exact e

end
end Theory.MatrixOscillator.Minor
