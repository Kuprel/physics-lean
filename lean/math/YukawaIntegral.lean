import Mathlib
import math.Irreducible

/-!
# A Gaussian integral with an inverse square in the exponent

For c > 0 the substitution u = t − c/t maps the positive axis onto
the line. The two terms of its Jacobian contribute equally, by the
involution t ↦ c/t. This evaluates the radial integral needed for a
massive static Green function without a contour argument.
-/
namespace Theory.YukawaIntegral
noncomputable section
open Set MeasureTheory Real

theorem inversion (f : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), (t^2)⁻¹ * f t⁻¹) = ∫ t in Ioi (0 : ℝ), f t := by
  refine Eq.trans ?_ (integral_comp_rpow_Ioi f (p := -1) (by norm_num))
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hp : 0 < t := ht
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hp.le, Real.rpow_two,
    Real.rpow_neg_one, smul_eq_mul, abs_neg, abs_one, one_mul]

variable {c : ℝ}

theorem onto (hc : 0 < c) : (fun t : ℝ => t - c/t) '' Ioi (0 : ℝ) = univ := by
  apply eq_univ_of_forall
  intro y
  let u := Real.sqrt (y^2 + 4*c)
  have hu : u^2 = y^2 + 4*c := Real.sq_sqrt (by positivity)
  have hp : 0 < (y + u) / 2 := by
    have hn : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  refine ⟨(y + u) / 2, hp, ?_⟩
  change (y + u) / 2 - c / ((y + u) / 2) = y
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff hp.ne']
  nlinarith

theorem substitute (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), (1 + c/t^2) * f (t-c/t)) = ∫ u, f u := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun s => s - c/s) (1 + c/t^2) (Ioi 0) t := by
    have hp : 0 < t := ht
    have h := (hasDerivAt_id' t).sub ((hasDerivAt_const t c).div (hasDerivAt_id' t) hp.ne')
    convert h.hasDerivWithinAt (s := Ioi 0) using 1 <;> try rfl
    ring
  have hi : StrictMonoOn (fun t : ℝ => t - c/t) (Ioi 0) := by
    intro a ha b _ hab
    exact sub_lt_sub hab (div_lt_div_of_pos_left hc ha hab)
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi.injOn f
  rw [onto hc, setIntegral_univ] at e
  rw [e]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [abs_of_pos (by positivity : 0 < 1 + c/t^2), smul_eq_mul]

theorem symmetry (hc : 0 < c) (f : ℝ → ℝ) (he : ∀ t > 0, f (c/t) = f t) :
    (∫ t in Ioi (0 : ℝ), c/t^2 * f t) = ∫ t in Ioi (0 : ℝ), f t := by
  have hi := inversion (fun t => f (c*t))
  rw [integral_comp_mul_left_Ioi f 0 hc, mul_zero, smul_eq_mul] at hi
  rw [← mul_inv_cancel_left₀ hc.ne' (∫ t in Ioi (0 : ℝ), f t), ← hi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← div_eq_mul_inv c t, he t ht]
  ring

theorem shifted {b : ℝ} (hb : 0 < b) (hc : 0 < c) :
    2 * (∫ t in Ioi (0 : ℝ), Real.exp (-b * (t-c/t)^2)) = Real.sqrt (π/b) := by
  let f (t : ℝ) := Real.exp (-b * (t-c/t)^2)
  have he (t : ℝ) (ht : 0 < t) : f (c/t) = f t := by
    unfold f
    rw [div_div_cancel₀ hc.ne', ← neg_sub t, neg_sq]
  have h := substitute hc (fun x => Real.exp (-b * x^2))
  rw [integral_gaussian] at h
  have hs : (∫ t in Ioi (0 : ℝ), f t + c/t^2 * f t) = Real.sqrt (π/b) := by
    simpa only [add_mul, one_mul] using h
  have hp : IntegrableOn (fun t => f t + c/t^2 * f t) (Ioi (0 : ℝ)) := by
    by_contra hh
    exact (show Real.sqrt (π/b) ≠ 0 by positivity) (hs.symm.trans (integral_undef hh))
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    apply hp.mono' (by unfold f; fun_prop)
    filter_upwards with t
    unfold f
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_add_of_nonneg_right (by positivity)
  have hg : IntegrableOn (fun t => c/t^2 * f t) (Ioi (0 : ℝ)) := by
    have e : (fun t => f t + c/t^2 * f t) - f = (fun t => c/t^2 * f t) := by
      funext t
      simp
    rw [← e]
    exact hp.sub hf
  rw [integral_add hf hg, symmetry hc f he, ← two_mul] at hs
  exact hs

theorem radial {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    2 * (∫ t in Ioi (0 : ℝ), Real.exp (-(π * a^2) * t⁻¹^2) * Real.exp (-(π * r^2) * t^2)) =
    Real.exp (-(2*π*a*r)) * r⁻¹ := by
  have h : 2 * (∫ t in Ioi (0 : ℝ), Real.exp (-(π * r^2) * (t-(a/r)/t)^2)) =
      Real.sqrt (π / (π * r^2)) := by
    rcases ha.eq_or_lt with h0 | hp
    · rw [← h0]
      simp only [zero_div, sub_zero]
      rw [integral_gaussian_Ioi]
      ring
    · exact shifted (by positivity) (by positivity)
  rw [show π / (π * r^2) = r⁻¹ ^ 2 by field_simp, Real.sqrt_sq (by positivity)] at h
  rw [← h, mul_left_comm (Real.exp _) 2]
  apply congrArg (2 * ·)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hp : 0 < t := ht
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

end
end Theory.YukawaIntegral
