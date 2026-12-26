import Mathlib
import math.Irreducible

/-!
# A polynomial inverse for the wall marginal

The input x is a marginal density bounded between 1/b and b.
The degree n−1 inverse uses a Chebyshev residual. For n ≥ b its
relative error is at most one third, uniformly down to the lower
endpoint. The definition also works at b = 1.
-/
namespace Theory.WallReciprocal
noncomputable section
set_option autoImplicit false
open Polynomial Polynomial.Chebyshev

def level (b : ℝ) := 1 + 2 / b^2

def height (b : ℝ) (n : ℕ) := (T ℝ n).eval (level b)

def numerator (b : ℝ) (n : ℕ) : ℝ[X] :=
  C (height b n) - (T ℝ n).comp (C (level b) - C (2/b) * X)

def approx (b : ℝ) (n : ℕ) : ℝ[X] :=
  C ((height b n)⁻¹) * (numerator b n).divX

theorem degree (b : ℝ) (n : ℕ) : (approx b n).natDegree ≤ n - 1 := by
  have l : (C (level b) - C (2/b) * X).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_divX_eq_natDegree_tsub_one]
  apply Nat.sub_le_sub_right
  apply (natDegree_sub_le _ _).trans
  refine max_le (by simp) (natDegree_comp_le.trans ?_)
  simpa [natDegree_T] using Nat.mul_le_mul_left n l

theorem formula (b : ℝ) (n : ℕ) (x : ℝ) :
    x * (approx b n).eval x =
      (height b n)⁻¹ * (height b n - (T ℝ n).eval (level b - (2/b)*x)) := by
  have c : (numerator b n).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [numerator,eval_comp,height]
  have h := congrArg (eval x) (X_mul_divX_add (numerator b n))
  rw [c,eval_add,eval_C,add_zero,eval_mul,eval_X] at h
  rw [approx,eval_mul,eval_C,mul_left_comm,h,numerator,eval_sub,eval_C,eval_comp,
    eval_sub,eval_mul,eval_C,eval_C,eval_X]

theorem growth {u : ℝ} (h : 1 ≤ u) (n : ℕ) :
    1 + (n:ℝ)^2*(u-1) ≤ (T ℝ n).eval u ∧
    (2*(n:ℝ)+1)*(u-1) ≤ (T ℝ (n+1 : ℕ)).eval u - (T ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left (one_le_eval_T_real (↑n+1) h) (sub_nonneg.mpr h)
    push_cast at *
    rw [show (n:ℤ)+1+1 = n+2 by ring,T_add_two,eval_sub,eval_mul,eval_mul,eval_X,
      show (2 : ℝ[X]).eval u = 2 by simp]
    constructor <;> linarith only [ih.1,ih.2,a]

variable {b x : ℝ} {n : ℕ}

theorem height_bound (p : 0 < b) (k : b ≤ n) : 3 ≤ height b n := by
  have h : 1 ≤ level b := le_add_of_nonneg_right (by positivity)
  apply le_trans _ (growth h n).1
  rw [level,add_sub_cancel_left]
  have t := pow_le_pow_left₀ p.le k 2
  field_simp
  linarith

theorem inside (p : 0 < b) (l : 1 ≤ b*x) (r : x ≤ b) :
    |level b - (2/b)*x| ≤ 1 := by
  rw [level,abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left r p.le]
  field_simp
  linarith

theorem error (p : 0 < b) (l : 1 ≤ b*x) (r : x ≤ b) (k : b ≤ n) :
    |1 - x * (approx b n).eval x| ≤ 1/3 := by
  have c := height_bound p k
  have d : 0 < height b n := by linarith
  have e := abs_eval_T_real_le_one n (inside p l r)
  have iden (t : ℝ) : 1 - (height b n)⁻¹ * (height b n - t) = t / height b n := by
    field_simp
    ring
  rw [formula,iden,abs_div,abs_of_pos d,div_le_div_iff₀ d (by norm_num : (0:ℝ) < 3)]
  linarith

end
end Theory.WallReciprocal
