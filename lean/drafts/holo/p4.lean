import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.Holography

open Set MeasureTheory Filter Topology Real Matrix

/-! ## Bekenstein -/

theorem black_hole_saturates_bekenstein (G hbar c kB M : ℝ) (hc : c ≠ 0) :
    2 * π * kB * (2 * G * M / c ^ 2) * (M * c ^ 2) / (hbar * c)
      = FromAxioms.Scales.entropy G hbar c kB M := by
  unfold FromAxioms.Scales.entropy
  field_simp
  ring

theorem bekenstein_gap (G hbar c kB R E : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c) :
    kB * (4 * π * R ^ 2) / (4 * (G * hbar / c ^ 3)) - 2 * π * kB * R * E / (hbar * c)
      = π * kB * R * c ^ 3 / (G * hbar) * (R - 2 * G * E / c ^ 4) := by
  field_simp

theorem bekenstein_le_area_bound_iff (G hbar c kB R E : ℝ) (hG : 0 < G) (hh : 0 < hbar)
    (hc : 0 < c) (hk : 0 < kB) (hR : 0 < R) :
    2 * π * kB * R * E / (hbar * c) ≤ kB * (4 * π * R ^ 2) / (4 * (G * hbar / c ^ 3))
      ↔ 2 * G * E / c ^ 4 ≤ R := by
  have hpos : 0 < π * kB * R * c ^ 3 / (G * hbar) := by positivity
  rw [← sub_nonneg, bekenstein_gap G hbar c kB R E hG hh hc, mul_nonneg_iff_of_pos_left hpos,
    sub_nonneg]

theorem bekenstein_eq_area_bound_iff (G hbar c kB R E : ℝ) (hG : 0 < G) (hh : 0 < hbar)
    (hc : 0 < c) (hk : 0 < kB) (hR : 0 < R) :
    2 * π * kB * R * E / (hbar * c) = kB * (4 * π * R ^ 2) / (4 * (G * hbar / c ^ 3))
      ↔ R = 2 * G * E / c ^ 4 := by
  have hpos : 0 < π * kB * R * c ^ 3 / (G * hbar) := by positivity
  have key := bekenstein_gap G hbar c kB R E hG hh hc
  constructor
  · intro h
    have h2 : π * kB * R * c ^ 3 / (G * hbar) * (R - 2 * G * E / c ^ 4) = 0 := by
      rw [← key, h, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hpos.ne'
    · linarith
  · intro h
    have h3 : R - 2 * G * E / c ^ 4 = 0 := by linarith
    rw [h3, mul_zero] at key
    linarith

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

end FromAxioms.Holography
