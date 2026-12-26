import math.AdSDelayEstimate

/-!
# A fixed-radius clock in the time dependent geometry

In units of AdS radius one, use the radial part of the metric
ds² = (−A exp(−2δ) dt² + A⁻¹ dx²) / cos² x.
The clock at constant x has rate sqrt(A) exp(−δ) / cos x.
Both the radial null condition and this rate are checked below.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

def radialMetric (s : Evolution) (t x dt₀ dx₀ : ℝ) :=
  (-s.A (t,x) * exp (-2*s.δ (t,x)) * dt₀^2 + dx₀^2 / s.A (t,x)) / cos x^2

def lapseAt (s : Evolution) (y t : ℝ) := √(s.A (t,y)) * exp (-s.δ (t,y)) / cos y

def observerTime (s : Evolution) (y t : ℝ) := ∫ z in (0:ℝ)..t, lapseAt s y z

theorem observer_rate (s : Evolution) (y t : ℝ) :
    HasDerivAt (observerTime s y) (lapseAt s y t) t := by
  have c : Continuous (lapseAt s y) :=
    ((((smooth_A s).continuous.comp (continuous_id.prodMk continuous_const)).sqrt).mul
      (continuous_exp.comp ((smooth_δ s).continuous.comp (continuous_id.prodMk continuous_const)).neg)).div_const _
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

variable {s : Evolution} {T t y ε : ℝ}
  (h : s.solves T) (u : t ∈ Icc (0:ℝ) T) (p : y ∈ interiorRadius)
include h u p

theorem radial_null : radialMetric s t y 1 (-s.speed (t,y)) = 0 := by
  have a := pos h u (Ioo_subset_Icc_self p)
  rw [radialMetric,Evolution.speed,neg_sq,mul_pow,← exp_natCast_mul]
  push_cast
  rw [show 2 * -s.δ (t,y) = -2*s.δ (t,y) by ring]
  rw [div_eq_zero_iff]
  left
  field_simp
  ring

theorem observer_square : radialMetric s t y 1 0 = -(lapseAt s y t)^2 := by
  have a := pos h u (Ioo_subset_Icc_self p)
  rw [radialMetric,lapseAt,div_pow,mul_pow,sq_sqrt a.le,← exp_natCast_mul]
  push_cast
  rw [show 2 * -s.δ (t,y) = -2*s.δ (t,y) by ring,zero_pow (by decide : 2 ≠ 0),zero_div]
  ring

theorem observer_pos : 0 < lapseAt s y t :=
  div_pos (mul_pos (sqrt_pos.mpr (pos h u (Ioo_subset_Icc_self p))) (exp_pos _)) (co p)

theorem observer_speed : s.speed (t,y) = √(s.A (t,y)) * cos y * lapseAt s y t := by
  rw [lapseAt,mul_assoc, mul_div_cancel₀ _ (co p).ne',← mul_assoc,← sq,
    sq_sqrt (pos h u (Ioo_subset_Icc_self p)).le]
  rfl

theorem speed_le_observer : s.speed (t,y) ≤ lapseAt s y t := by
  rw [observer_speed h u p]
  have q : √(s.A (t,y)) ≤ 1 := sqrt_le_one.mpr (A_le h u p)
  exact mul_le_of_le_one_left (observer_pos h u p).le
    ((mul_le_of_le_one_right (sqrt_nonneg _) (cos_le_one _)).trans q)

theorem observer_le_speed (k : y ≤ 1) (a : ε ≤ s.A (t,y)) :
    (√ε / 2) * lapseAt s y t ≤ s.speed (t,y) := by
  rw [observer_speed h u p]
  apply mul_le_mul_of_nonneg_right _ (observer_pos h u p).le
  rw [div_eq_mul_one_div]
  exact mul_le_mul (sqrt_le_sqrt a) (trig p k).1 (by norm_num) (sqrt_nonneg _)

end
end Theory.AdSConcentration
