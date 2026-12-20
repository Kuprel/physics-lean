import math.DropletVacancyWords
import math.DropletCellFourth

/-!
# Two quadratic insertions versus one quartic insertion

With the same endpoints the ratio of these amplitudes depends
only on the rank. It is negative in the fixed monomial convention.
The squared ratio is a rational function.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false

variable {N k : ℕ}

def relative (N : ℕ) :=
  ((N:ℝ) * (N+1) / ((N:ℝ)^2+3*N+3)) *
    Real.sqrt (Cell.centered N 4) / Cell.centered N 2

def quotient (x : ℝ) :=
  (x+1)*(x^4-6*x^2+18) / ((x-1)*(x^2+3*x+3)^2)

theorem relative_pos (h : 4 ≤ N) : 0 < relative N := by
  have a := Cell.positive (by decide : 2 ≤ 4) h
  have b := Cell.positive le_rfl (by omega : 2 ≤ N)
  have : 0 < N := by omega
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr a)) b

theorem relative_sq (h : 4 ≤ N) : relative N ^ 2 = quotient N := by
  have a : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have b : 0 < (N:ℝ)-1 := by linarith
  have : 0 < (N:ℝ) := by linarith
  rw [relative,quotient,div_pow,mul_pow,Real.sq_sqrt (Cell.positive (by decide) h).le,
    Cell.fourth_centered h,Cell.second_centered (by omega),
    show (N:ℝ)^2-1 = (N-1:ℝ)*(N+1) by ring]
  field_simp
  ring

theorem harmonic_split (n : 0 < N) :
    harmonic N 2 ^ 2 =
      -((((N:ℝ) * (N+1) / ((N:ℝ)^2+3*N+3)) : ℝ) : ℂ) * harmonic N 4 := by
  have a : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  have b : (N:ℂ)^2+3*N+3 ≠ 0 := by
    exact_mod_cast (by positivity : (N:ℝ)^2+3*N+3 ≠ 0)
  rw [harmonic,harmonic,offset]
  push_cast
  rw [neg_mul,div_mul_eq_mul_div,← neg_div,eq_div_iff b]
  field_simp
  ring

theorem response_split (h : 4 ≤ N) :
    response N [2,2] = -(relative N : ℂ) * response N [4] := by
  have u : 2 ≤ N := by omega
  have v : (Real.sqrt (Cell.centered N 4):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Cell.positive (by decide) h)).ne'
  simp only [response,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ← sq,unit,← Complex.ofReal_pow,Real.sq_sqrt (Cell.positive le_rfl u).le]
  have t (x y z c : ℂ) (d : y ≠ 0) : -x*c/z = -(x*y/z) * (c/y) := by
    simp only [div_eq_mul_inv]
    field_simp
  rw [harmonic_split (by omega)]
  unfold relative
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  exact t _ _ _ _ v

theorem split (h : k ≤ N) (d : 4 ≤ k) :
    sequence N k [2,2] = -(relative N : ℂ) * sequence N k [4] := by
  rw [sequence_eq h (show [2,2].sum ≤ k from d) (by simp),
    sequence_eq h (show [4].sum ≤ k from d) (by simp),response_split (d.trans h),mul_assoc]
  rfl

theorem split_power (h : k ≤ N) (d : 4 ≤ k) :
    ‖sequence N k [2,2]‖^2 = quotient N * ‖sequence N k [4]‖^2 := by
  rw [split h d,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    relative_sq (d.trans h)]

end
end Theory.Droplet.Vacancy
