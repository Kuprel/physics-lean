import math.AdSScale

/-!
# Light speed and the metric coefficient

The logarithmic slope of the characteristic speed against the geometric
factor equals (1−A)/A. Its finite difference reads the same quantity
somewhere on the annulus. A pointwise small A conversely gives a large
speed contrast across the next doubling of the radius.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t x y : ℝ}

theorem factor_double (p : x ∈ interiorRadius) (q : 2*x ∈ interiorRadius) :
    4 * factor x ≤ factor (2*x) := by
  have a := co p
  have b := co q
  have c : cos (2*x) ≤ cos x ^ 2 := by
    rw [cos_two_mul]
    linarith only [sq_nonneg (sin x),sin_sq_add_cos_sq x]
  have d := (pow_le_pow_left₀ b.le c 4).trans
    (show (cos x^2)^4 ≤ cos x^6 by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one a.le (cos_le_one _) (by norm_num))
  rw [factor,factor,sin_two_mul,← mul_div_assoc,div_le_div_iff₀ (pow_pos a _) (pow_pos b _)]
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg (sin x))]

theorem log_factor (p : x ∈ interiorRadius) :
    HasDerivAt (fun z => log (factor z)) (drift x) x := by
  have k := (coeff p).1.ne'
  exact ((factor_deriv p).log k).congr_deriv (mul_div_cancel_right₀ _ k)

variable (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
include h u

theorem log_speed (p : x ∈ interiorRadius) :
    HasDerivAt (fun z => log (s.speed (t,z)))
      (drift x * (1 - s.A (t,x)) / s.A (t,x)) x := by
  apply ((speed_deriv h u p).log (one_pos.trans_le (speed_ge h u p)).ne').congr_deriv
  have j := (pos h u (Ioo_subset_Icc_self p)).ne'
  rw [Evolution.speed]
  field_simp

theorem slope_readout (p : x ∈ interiorRadius) (q : y ∈ interiorRadius) (l : x < y) :
    ∃ z ∈ Ioo x y, s.A (t,z) * log (s.speed (t,y) / s.speed (t,x)) =
      (1 - s.A (t,z)) * log (factor y / factor x) := by
  obtain ⟨z,m,g⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun r => log (s.speed (t,r))) (fun r => drift r * (1 - s.A (t,r)) / s.A (t,r)) l
    (fun _ v => (log_speed h u (between p q v)).continuousAt.continuousWithinAt)
    (fun _ v => log_speed h u (between p q (Ioo_subset_Icc_self v)))
    (fun r => log (factor r)) drift
    (fun _ v => (log_factor (between p q v)).continuousAt.continuousWithinAt)
    (fun _ v => log_factor (between p q (Ioo_subset_Icc_self v)))
  have c := between p q (Ioo_subset_Icc_self m)
  have k := (pos h u (Ioo_subset_Icc_self c)).ne'
  refine ⟨z,m,?_⟩
  rw [log_div (one_pos.trans_le (speed_ge h u q)).ne' (one_pos.trans_le (speed_ge h u p)).ne',
    log_div (coeff q).1.ne' (coeff p).1.ne']
  field_simp at g
  apply mul_left_cancel₀ (coeff c).2.1.ne'
  linear_combination -g

theorem double_speed (p : x ∈ interiorRadius) (q : 2*x ∈ interiorRadius) :
    3/4 * s.speed (t,x) ≤ s.A (t,x) * s.speed (t,2*x) := by
  have k := (edge h u p q (by linarith only [p.1]) (by norm_num : (0:ℝ) ≤ 3/4)
    (by linarith only [factor_double p q]) (b := 1) (by linarith only [(coeff p).1])).1
  have r : exp (-drop s t x (2*x)) * exp (-s.δ (t,2*x)) = exp (-s.δ (t,x)) := by
    rw [← exp_add,drop]
    ring_nf
  have w := mul_le_mul_of_nonneg_right k (exp_pos (-s.δ (t,2*x))).le
  rw [mul_assoc,r] at w
  rw [Evolution.speed,Evolution.speed,mul_left_comm]
  exact mul_le_mul_of_nonneg_left w (pos h u (Ioo_subset_Icc_self p)).le

end
end Theory.AdSConcentration
