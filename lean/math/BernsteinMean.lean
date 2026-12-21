import math.BernsteinError

/-!
# Concentration on a prescribed physical time

Use n squared steps of length 1/n and let each step move with
probability 1−exp(−t/n). The mean tends to t while the variance
tends to zero.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set Filter Topology WilsonHankel

variable {t : ℝ}

def stay (t : ℝ) (n : ℕ) := exp (-t*(n:ℝ)⁻¹)

theorem stay_bounds (p : 0 < t) (n : ℕ) : 0 ≤ stay t n ∧ stay t n ≤ 1 := by
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (by positivity))⟩

theorem stay_limit (t : ℝ) : Tendsto (stay t) atTop (𝓝 1) := by
  have b := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (-t)).rexp
  rwa [mul_zero,exp_zero] at b

theorem step_mean (t : ℝ) {n : ℕ} (p : 0 < n) :
    t*stay t n ≤ n*(1-stay t n) ∧ n*(1-stay t n) ≤ t := by
  have b : 0 < (n:ℝ) := by positivity
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (t*(n:ℝ)⁻¹))
    (exp_pos (-t*(n:ℝ)⁻¹)).le
  rw [← exp_add,neg_mul,add_neg_cancel,exp_zero,← neg_mul] at a
  have c := add_one_le_exp (-t*(n:ℝ)⁻¹)
  change -t*(n:ℝ)⁻¹+1 ≤ stay t n at c
  change (t*(n:ℝ)⁻¹+1)*stay t n ≤ 1 at a
  field_simp at a c
  constructor <;> linarith only [a,c]

theorem mean_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-stay t n)) atTop (𝓝 t) := by
  have a := (stay_limit t).const_mul t
  rw [mul_one] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
    ((eventually_gt_atTop (0:ℕ)).mono fun _ p => (step_mean t p).1)
    ((eventually_gt_atTop (0:ℕ)).mono fun _ p => (step_mean t p).2)

theorem spread_limit (t : ℝ) :
    Tendsto (fun n : ℕ => spread t (stay t n) (n:ℝ)⁻¹ (n^2) 0) atTop (𝓝 0) := by
  have a := (((mean_limit t).sub_const t).pow 2).add
    ((stay_limit t).mul ((stay_limit t).const_sub 1))
  rw [sub_self,sub_self,one_mul,zero_pow (by decide : 2 ≠ 0),zero_add] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
  unfold spread
  rw [Nat.cast_zero,zero_mul,zero_add,Nat.cast_pow]
  have b : 0 < (n:ℝ) := by positivity
  rw [show (n:ℝ)^2*(1-stay t n)*(n:ℝ)⁻¹ = (n:ℝ)*(1-stay t n) by field_simp,
    show (n:ℝ)^2*stay t n*(1-stay t n)*((n:ℝ)⁻¹)^2 = stay t n*(1-stay t n) by field_simp]

end
end Theory.LaplaceTests
