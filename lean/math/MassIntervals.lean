import math.MassCount

/-!
# Finite-radius inequalities for inversion of the scalar kernel

A single second difference brackets the cumulative mass at two distinct
radii. This version keeps a strictly positive separation scale t fixed
and varies only the location of the test.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

variable {μ : Measure ℝ} {F : ℝ → ℝ} {t x y : ℝ}

theorem interval_bounds (p : 0 < t) (a : 0 < x) (b : x < y) {h : ℝ}
    (u : 0 < h) (k : (t*x)^2+2*h = (t*y)^2) {z : ℝ} (v : 0 ≤ z) :
    2*h^2 * (Iic x).indicator (fun _ => (1:ℝ)) z ≤ diff ((t*x)^2) h ((t*z)^2) ∧
    diff ((t*x)^2) h ((t*z)^2) ≤ 2*h^2 * (Iic y).indicator (fun _ => (1:ℝ)) z := by
  constructor
  · by_cases w : z ≤ x
    · have g : (t*z)^2 ≤ (t*x)^2 := by gcongr
      rw [indicator_of_mem (show z ∈ Iic x from w),diff_full u g,mul_one]
    rw [indicator_of_notMem (show z ∉ Iic x from w),mul_zero]
    exact (diff_bounds u _ _).1
  by_cases w : z ≤ y
  · rw [indicator_of_mem (show z ∈ Iic y from w),mul_one]
    exact (diff_bounds u _ _).2
  have j : 0 < y := a.trans b
  have g : (t*x)^2+2*h ≤ (t*z)^2 := by
    rw [k]
    have e : y ≤ z := le_of_not_ge w
    gcongr
  rw [indicator_of_notMem (show z ∉ Iic y from w),mul_zero,diff_zero u g]

end
end Theory.MassUV
