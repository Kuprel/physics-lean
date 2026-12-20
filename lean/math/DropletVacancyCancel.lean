import math.DropletVacancySplit

/-!
# Residual power when the two paths are added with equal coefficients

The two paths have opposite signs and unequal magnitudes at every
finite rank. Relative to the direct order-four path, the sum has
power asymptotic to 4/N².
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {N k : ℕ}

theorem relative_lt (h : 4 ≤ N) : relative N < 1 := by
  have a : (4:ℝ) ≤ N := by exact_mod_cast h
  have b : 0 < (N:ℝ)-1 := by linarith
  have u : 0 < 15*(N:ℝ)^2-27 := by nlinarith
  have v : 0 < 9*(N:ℝ)^2-27 := by nlinarith
  have n : 0 < (N:ℝ) := by linarith
  have p : 0 < 4*(N:ℝ)^4+(15*(N:ℝ)^2-27)*N+(9*(N:ℝ)^2-27) := by positivity
  have t : relative N ^ 2 < 1 := by
    rw [relative_sq h,quotient,div_lt_one (by positivity)]
    linarith
  nlinarith

def deficit (x : ℝ) :=
  (4+15*x+9*x^2-27*x^3-27*x^4) / ((1-x)*(1+3*x+3*x^2)^2)

theorem scaled_deficit {x : ℝ} (h : 4 ≤ x) :
    x * (1-quotient x) = deficit x⁻¹ := by
  have n : 0 < x := by linarith
  have p : 0 < x-1 := by linarith
  have a : 0 < 1-x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [quotient,deficit]
  field_simp
  ring

theorem deficit_limit :
    Tendsto (fun N : ℕ => (N:ℝ) * (1-relative N ^ 2)) atTop (𝓝 4) := by
  have c : ContinuousAt deficit 0 := by
    unfold deficit
    fun_prop (disch := norm_num)
  have a : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have t := c.tendsto.comp a
  rw [show deficit 0 = 4 by norm_num [deficit]] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 4] with N h
  rw [Function.comp_apply,relative_sq h,scaled_deficit (by exact_mod_cast h)]

theorem relative_limit : Tendsto relative atTop (𝓝 1) := by
  have t := deficit_limit.div_atTop tendsto_natCast_atTop_atTop
  have e := (t.const_sub 1).sqrt
  rw [sub_zero,Real.sqrt_one] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 4] with N h
  have n : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [mul_div_cancel_left₀ _ n,sub_sub_cancel,Real.sqrt_sq (relative_pos h).le]

theorem cancel_limit :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (1-relative N)^2) atTop (𝓝 4) := by
  have t := (deficit_limit.div (relative_limit.const_add 1) (by norm_num)).pow 2
  norm_num at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 4] with N h
  have a := relative_pos h
  rw [show 1-relative N^2 = (1-relative N)*(1+relative N) by ring,
    ← mul_assoc,mul_div_cancel_right₀ _ (by positivity),mul_pow]

theorem combined (h : k ≤ N) (d : 4 ≤ k) :
    ‖sequence N k [4] + sequence N k [2,2]‖^2 =
    (1-relative N)^2 * ‖sequence N k [4]‖^2 := by
  rw [split h d,neg_mul,← sub_eq_add_neg,← one_sub_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end
end Theory.Droplet.Vacancy
