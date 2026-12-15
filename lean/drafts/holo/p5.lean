import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.Holography

open Set MeasureTheory Filter Topology Real Matrix

/-! ## The calibration -/

/-- The calibration function. -/
noncomputable def calib (x z : ℝ) : ℝ := Real.log (z / (Real.sqrt (x ^ 2 + z ^ 2) + x))

theorem sqrt_add_pos (x z : ℝ) (hz : 0 < z) : 0 < Real.sqrt (x ^ 2 + z ^ 2) + x := by
  have h1 : Real.sqrt (x ^ 2) < Real.sqrt (x ^ 2 + z ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at h1
  have h2 := neg_abs_le x
  linarith

theorem calib_hasDerivAt (x z : ℝ → ℝ) (x' z' t : ℝ) (hx : HasDerivAt x x' t)
    (hz : HasDerivAt z z' t) (hpos : 0 < z t) :
    HasDerivAt (fun τ => calib (x τ) (z τ))
      ((x t * z' - z t * x') / (Real.sqrt (x t ^ 2 + z t ^ 2) * z t)) t := by
  have hr2 : 0 < x t ^ 2 + z t ^ 2 := by positivity
  have hr : 0 < Real.sqrt (x t ^ 2 + z t ^ 2) := Real.sqrt_pos.mpr hr2
  have hden : 0 < Real.sqrt (x t ^ 2 + z t ^ 2) + x t := sqrt_add_pos _ _ hpos
  have hsq : HasDerivAt (fun τ => x τ ^ 2 + z τ ^ 2) (2 * x t * x' + 2 * z t * z') t := by
    have h := (hx.pow 2).add (hz.pow 2)
    refine h.congr_deriv ?_
    simp
  have hsqrt : HasDerivAt (fun τ => Real.sqrt (x τ ^ 2 + z τ ^ 2))
      ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2))) t :=
    hsq.sqrt hr2.ne'
  have hd : HasDerivAt (fun τ => Real.sqrt (x τ ^ 2 + z τ ^ 2) + x τ)
      ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2)) + x') t :=
    hsqrt.fun_add hx
  have hq : HasDerivAt (fun τ => z τ / (Real.sqrt (x τ ^ 2 + z τ ^ 2) + x τ))
      ((z' * (Real.sqrt (x t ^ 2 + z t ^ 2) + x t)
          - z t * ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2)) + x'))
        / (Real.sqrt (x t ^ 2 + z t ^ 2) + x t) ^ 2) t :=
    hz.fun_div hd hden.ne'
  have hlog : HasDerivAt (fun τ => Real.log (z τ / (Real.sqrt (x τ ^ 2 + z τ ^ 2) + x τ)))
      ((z' * (Real.sqrt (x t ^ 2 + z t ^ 2) + x t)
          - z t * ((2 * x t * x' + 2 * z t * z') / (2 * Real.sqrt (x t ^ 2 + z t ^ 2)) + x'))
        / (Real.sqrt (x t ^ 2 + z t ^ 2) + x t) ^ 2
        / (z t / (Real.sqrt (x t ^ 2 + z t ^ 2) + x t))) t :=
    hq.log (div_pos hpos hden).ne'
  refine hlog.congr_deriv ?_
  have hrr : Real.sqrt (x t ^ 2 + z t ^ 2) ^ 2 = x t ^ 2 + z t ^ 2 := Real.sq_sqrt hr2.le
  generalize Real.sqrt (x t ^ 2 + z t ^ 2) = r at hr hden hrr ⊢
  field_simp
  linear_combination z' * hrr

/-- The derivative of the calibration is at most the speed of the curve. -/
theorem abs_calib_deriv_le (x z x' z' : ℝ) (hz : 0 < z) :
    |(x * z' - z * x') / (Real.sqrt (x ^ 2 + z ^ 2) * z)| ≤ Real.sqrt (x' ^ 2 + z' ^ 2) / z := by
  have hr2 : 0 < x ^ 2 + z ^ 2 := by positivity
  have hr : 0 < Real.sqrt (x ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hr2
  have hcs : |x * z' - z * x'| ≤ Real.sqrt (x ^ 2 + z ^ 2) * Real.sqrt (x' ^ 2 + z' ^ 2) := by
    rw [← Real.sqrt_mul hr2.le]
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg (x * x' + z * z')]
  rw [abs_div, abs_of_pos (mul_pos hr hz), div_le_div_iff₀ (mul_pos hr hz) hz]
  calc |x * z' - z * x'| * z
      ≤ Real.sqrt (x ^ 2 + z ^ 2) * Real.sqrt (x' ^ 2 + z' ^ 2) * z :=
        mul_le_mul_of_nonneg_right hcs hz.le
    _ = Real.sqrt (x' ^ 2 + z' ^ 2) * (Real.sqrt (x ^ 2 + z ^ 2) * z) := by ring

/-- The calibration is continuous along a continuous curve in the upper half plane. -/
theorem calib_continuousOn (x z : ℝ → ℝ) (S : Set ℝ) (hxc : ContinuousOn x S)
    (hzc : ContinuousOn z S) (hpos : ∀ t ∈ S, 0 < z t) :
    ContinuousOn (fun t => calib (x t) (z t)) S := by
  unfold calib
  have hden : ContinuousOn (fun t => Real.sqrt (x t ^ 2 + z t ^ 2) + x t) S :=
    (Real.continuous_sqrt.comp_continuousOn ((hxc.pow 2).add (hzc.pow 2))).add hxc
  refine ContinuousOn.log (hzc.div hden fun t ht => (sqrt_add_pos _ _ (hpos t ht)).ne') ?_
  intro t ht
  exact (div_pos (hpos t ht) (sqrt_add_pos _ _ (hpos t ht))).ne'

/-- The change of the calibration is at most the length of the curve. -/
theorem calib_sub_le_length (x z x' z' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hxc : ContinuousOn x (Icc a b)) (hzc : ContinuousOn z (Icc a b))
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hzd : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc a b, 0 < z t)
    (hint : IntegrableOn (fun t => Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t) (Icc a b)) :
    |calib (x b) (z b) - calib (x a) (z a)|
      ≤ ∫ t in a..b, Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t := by
  have hcont := calib_continuousOn x z (Icc a b) hxc hzc hpos
  have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun τ => calib (x τ) (z τ))
      ((x t * z' t - z t * x' t) / (Real.sqrt (x t ^ 2 + z t ^ 2) * z t)) t :=
    fun t ht => calib_hasDerivAt x z (x' t) (z' t) t (hxd t ht) (hzd t ht)
      (hpos t (Ioo_subset_Icc_self ht))
  have hbound : ∀ t ∈ Ioo a b,
      |(x t * z' t - z t * x' t) / (Real.sqrt (x t ^ 2 + z t ^ 2) * z t)|
        ≤ Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t :=
    fun t ht => abs_calib_deriv_le _ _ _ _ (hpos t (Ioo_subset_Icc_self ht))
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hcont
    (fun t ht => (hder t ht).hasDerivWithinAt) hint
    (fun t ht => (le_abs_self _).trans (hbound t ht))
  have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hcont.neg
    (fun t ht => (hder t ht).neg.hasDerivWithinAt) hint
    (fun t ht => (neg_le_abs _).trans (hbound t ht))
  simp only [Pi.neg_apply] at h2
  rw [abs_le]
  constructor <;> linarith


/-! ## Arcs -/

/-- The length of a curve in the half plane. -/
noncomputable def hypLength (L : ℝ) (x' z' z : ℝ → ℝ) (a b : ℝ) : ℝ :=
  L * ∫ t in a..b, Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t

theorem arc_speed (R t : ℝ) (hR : 0 < R) :
    Real.sqrt ((-(R * Real.sin t)) ^ 2 + (R * Real.cos t) ^ 2) / (R * Real.sin t)
      = (Real.sin t)⁻¹ := by
  have h : (-(R * Real.sin t)) ^ 2 + (R * Real.cos t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [h, Real.sqrt_sq hR.le, div_mul_eq_div_div, div_self hR.ne', one_div]

theorem calib_arc (R t : ℝ) (hR : 0 < R) :
    calib (R * Real.cos t) (R * Real.sin t) = Real.log (Real.sin t / (1 + Real.cos t)) := by
  have h : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  unfold calib
  rw [h, Real.sqrt_sq hR.le]
  congr 1
  rw [show R + R * Real.cos t = R * (1 + Real.cos t) by ring, mul_div_mul_left _ _ hR.ne']

theorem calib_arc_hasDerivAt (R t : ℝ) (hR : 0 < R) (ht : 0 < Real.sin t) :
    HasDerivAt (fun τ => calib (R * Real.cos τ) (R * Real.sin τ)) (Real.sin t)⁻¹ t := by
  have h := calib_hasDerivAt (fun τ => R * Real.cos τ) (fun τ => R * Real.sin τ)
    (R * -Real.sin t) (R * Real.cos t) t ((Real.hasDerivAt_cos t).const_mul R)
    ((Real.hasDerivAt_sin t).const_mul R) (mul_pos hR ht)
  refine h.congr_deriv ?_
  have hsq : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hsq, Real.sqrt_sq hR.le]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem arc_length_eq (L R t₁ t₂ : ℝ) (hR : 0 < R) (h1 : 0 < t₁) (h12 : t₁ ≤ t₂)
    (h2 : t₂ < π) :
    hypLength L (fun t => -(R * Real.sin t)) (fun t => R * Real.cos t)
        (fun t => R * Real.sin t) t₁ t₂
      = L * (calib (R * Real.cos t₂) (R * Real.sin t₂)
          - calib (R * Real.cos t₁) (R * Real.sin t₁)) := by
  have hsin : ∀ t ∈ Icc t₁ t₂, 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (h1.trans_le ht.1) (ht.2.trans_lt h2)
  unfold hypLength
  congr 1
  simp_rw [arc_speed R _ hR]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ => calib (R * Real.cos τ) (R * Real.sin τ)) ?_ ?_
  · intro t ht
    rw [uIcc_of_le h12] at ht
    exact calib_arc_hasDerivAt R t hR (hsin t ht)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12]
    exact Real.continuous_sin.continuousOn.inv₀ fun t ht => (hsin t ht).ne'

theorem semicircle_is_shortest (L x₀ R t₁ t₂ : ℝ) (hL : 0 ≤ L) (hR : 0 < R) (h1 : 0 < t₁)
    (h12 : t₁ ≤ t₂) (h2 : t₂ < π) (x z x' z' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hxc : ContinuousOn x (Icc a b)) (hzc : ContinuousOn z (Icc a b))
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hzd : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hpos : ∀ t ∈ Icc a b, 0 < z t)
    (hint : IntegrableOn (fun t => Real.sqrt (x' t ^ 2 + z' t ^ 2) / z t) (Icc a b))
    (hxa : x a = x₀ + R * Real.cos t₁) (hza : z a = R * Real.sin t₁)
    (hxb : x b = x₀ + R * Real.cos t₂) (hzb : z b = R * Real.sin t₂) :
    hypLength L (fun t => -(R * Real.sin t)) (fun t => R * Real.cos t)
        (fun t => R * Real.sin t) t₁ t₂
      ≤ hypLength L x' z' z a b := by
  have h := calib_sub_le_length (fun t => x t - x₀) z x' z' a b hab
    (hxc.sub continuousOn_const) hzc (fun t ht => (hxd t ht).sub_const x₀) hzd hpos hint
  simp only [hxa, hxb, hza, hzb, add_sub_cancel_left] at h
  rw [arc_length_eq L R t₁ t₂ hR h1 h12 h2]
  unfold hypLength
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hL

theorem log_ratio (s c : ℝ) (hs : 0 < s) (hc1 : 0 < 1 + c) (hc2 : 0 < 1 - c)
    (h : s ^ 2 + c ^ 2 = 1) :
    Real.log (s / (1 - c)) - Real.log (s / (1 + c)) = 2 * Real.log ((1 + c) / s) := by
  have h1 : ((1 + c) / s) ^ 2 = s / (1 - c) / (s / (1 + c)) := by
    field_simp
    nlinarith
  have h2 : (2 : ℝ) * Real.log ((1 + c) / s) = Real.log (((1 + c) / s) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  rw [h2, h1, Real.log_div (div_pos hs hc2).ne' (div_pos hs hc1).ne']

end FromAxioms.Holography
