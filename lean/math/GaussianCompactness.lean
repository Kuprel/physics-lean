import math.GaussianRadii

/-! # The unique maximum of enclosed Gaussian mass divided by radius -/
namespace Theory.GaussianRadii
open Real Set MeasureTheory
noncomputable section

def enclosed (x : ℝ) := ∫ t in (0:ℝ)..x, shell t
def balance (x : ℝ) := x * shell x - enclosed x
def ratio (x : ℝ) := enclosed x / x

theorem cont : Continuous shell := by unfold shell; fun_prop

theorem slope (x : ℝ) : HasDerivAt enclosed (shell x) x :=
  intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
    cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt

theorem derivative (x : ℝ) : HasDerivAt balance (2 * shell x * (1-x^2)) x := by
  have dx := hasDerivAt_id' x
  have dw := (((dx.pow 2).mul (dx.pow 2).neg.exp).const_mul (4 / √π))
  refine ((dx.mul dw).sub (slope x)).congr_deriv ?_
  simp only [shell,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
  ring

theorem rising : StrictMonoOn balance (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (derivative x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(derivative x).deriv]
  have hp : 0 < x := hx.1
  have h : 0 < 1 - x^2 := by nlinarith [hx.2]
  unfold shell
  positivity

theorem falling : StrictAntiOn balance (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x _ => (derivative x).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro x hx
  rw [(derivative x).deriv]
  have h : 1 < x := hx
  have hp : 0 < x := by linarith
  exact mul_neg_of_pos_of_neg (by unfold shell; positivity) (by nlinarith)

theorem before {x : ℝ} (hp : 0 < x) (hx : x ≤ 1) : 0 < balance x := by
  have h := rising (left_mem_Icc.mpr zero_le_one) ⟨hp.le,hx⟩ hp
  simpa only [balance,zero_mul,enclosed,intervalIntegral.integral_same,sub_zero] using h

theorem after : balance 3 < 0 := by
  have hlow : (4 / √π) * exp (-1) / 3 ≤ enclosed 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (f := fun t : ℝ => (4 / √π * exp (-1)) * t^2)
      (by apply Continuous.intervalIntegrable; fun_prop) (cont.intervalIntegrable 0 1)
      (fun t ht => by
        unfold shell
        rw [mul_assoc,mul_comm (exp (-1))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [ht.1,ht.2])) (sq_nonneg _))
    rw [intervalIntegral.integral_const_mul,integral_pow] at h
    unfold enclosed
    norm_num at h
    linarith
  have hmono : enclosed 1 ≤ enclosed 3 := by
    have hm : Monotone enclosed := monotone_of_deriv_nonneg
      (fun x => (slope x).differentiableAt) (fun x => by rw [(slope x).deriv]; unfold shell; positivity)
    exact hm (by norm_num)
  have he : 81 < exp 8 := by
    have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 8
    rw [← Real.exp_natCast_mul] at h'
    norm_num at h'
    linarith
  have h₁ : exp (-1) = exp 8 * exp (-(3:ℝ)^2) := by rw [← exp_add]; norm_num
  rw [balance, sub_neg]
  refine lt_of_lt_of_le ?_ (hlow.trans hmono)
  rw [shell,h₁]
  nlinarith [mul_lt_mul_of_pos_right he (show 0 < 4 / √π * exp (-(3:ℝ)^2) by positivity)]

theorem root : ∃! x, 0 < x ∧ balance x = 0 := by
  have h := before zero_lt_one le_rfl
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 3 by norm_num)
    (f := balance) (fun t _ => (derivative t).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (balance 3) (balance 1) from ⟨after.le,h.le⟩)
  refine ⟨x,⟨lt_of_lt_of_le zero_lt_one hx.1,he⟩,?_⟩
  rintro y ⟨hy,e⟩
  have hy' : 1 < y := lt_of_not_ge fun h' => (before hy h').ne' e
  exact falling.injOn hy'.le hx.1 (e.trans he.symm)

theorem ratio_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt ratio (balance x / x^2) x := by
  simpa [balance,mul_comm] using! (slope x).div (hasDerivAt_id' x) hx.ne'

end
end Theory.GaussianRadii
