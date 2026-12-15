import FromAxioms.VacuumBoundary

/-!
# The two orders in the image sum for uniform acceleration

Pair the image at n with the one at −n−1. The resulting two regulators
are positive throughout the open strip. Only equality almost everywhere
in the real time variable will be needed below.
-/

namespace FromAxioms.ThermalImages
noncomputable section
open VacuumModes MeasureTheory Real

def shifted (s ε : ℝ) := (s : ℂ) - (ε : ℂ) * Complex.I

theorem images {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : z.re ≠ 0) :
    HasSum (fun n : ℤ => Unruh.inertial 1 (z - (n : ℂ) * β * Complex.I))
      (Unruh.thermal 1 β z) := by
  rcases lt_or_gt_of_ne hz with hn | hp
  · have h := (Equiv.neg ℤ).hasSum_iff.mpr
      (Unruh.hasSum_images 1 β one_ne_zero hβ (-z) (by simpa using hn))
    have he : Unruh.thermal 1 β (-z) = Unruh.thermal 1 β z := by
      simp [Unruh.thermal, neg_div]
    rw [he] at h
    refine h.congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, Unruh.inertial]
    rw [show -z - -(n : ℂ) * β * Complex.I = -(z - (n : ℂ) * β * Complex.I) by ring, neg_sq]
  · exact Unruh.hasSum_images 1 β one_ne_zero hβ z hp

theorem image {ε : ℝ} (he : 0 < ε) (s : ℝ) :
    Unruh.inertial 1 (shifted s ε) = modes (shifted s ε) 0 := by
  rw [(two_point (z := shifted s ε) (by simpa [shifted] using he) 0).2]
  simp [Unruh.inertial, div_neg]

theorem expansion {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (hb : ε < period a)
    {s : ℝ} (hs : s ≠ 0) :
    HasSum (fun n : ℕ =>
        modes (shifted s (ε + n * period a)) 0 +
        modes (shifted (-s) (period a - ε + n * period a)) 0)
      (accelerated a (shifted s ε)) := by
  have hp := he.trans hb
  rw [accelerated_eq ha (by simp [shifted, strip]; constructor <;> linarith),
    Unruh.vacuumOnWorldline_eq_thermal 1 a one_ne_zero ha.ne', mul_one]
  refine (images hp (z := shifted s ε) (by simpa [shifted] using hs)).nat_add_neg_add_one.congr_fun
    fun n => ?_
  rw [← image (by positivity : 0 < ε + n * period a),
    ← image (add_pos_of_pos_of_nonneg (sub_pos.mpr hb) (by positivity) :
      0 < period a - ε + n * period a)]
  congr 1
  · congr 1
    unfold shifted
    push_cast
    ring
  · have h (z : ℂ) : Unruh.inertial 1 z = Unruh.inertial 1 (-z) := by
      simp [Unruh.inertial]
    rw [h]
    congr 1
    unfold shifted
    push_cast
    ring

end
end FromAxioms.ThermalImages
