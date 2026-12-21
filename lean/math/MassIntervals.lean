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

theorem Law.local_finite (r : Law F μ) (x : ℝ) : μ (Iic x) ≠ ⊤ := by
  let b := max x 1
  have p : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  have v := r.cumulative_finite (inv_pos.mpr p)
  rw [inv_inv] at v
  exact ne_top_of_le_ne_top v (measure_mono (Iic_subset_Iic.mpr (le_max_left _ _)))

theorem Law.interval_integrable (r : Law F μ) (x : ℝ) :
    Integrable ((Iic x).indicator (fun _ => (1:ℝ))) μ :=
  (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const (r.local_finite _))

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

theorem Law.interval (r : Law F μ) (p : 0 < t) (a : 0 < x) (b : x < y) {h : ℝ}
    (u : 0 < h) (k : (t*x)^2+2*h = (t*y)^2) :
    2*h^2 * μ.real (Iic x) ≤ change μ t ((t*x)^2) h ∧
    change μ t ((t*x)^2) h ≤ 2*h^2 * μ.real (Iic y) := by
  have i := r.diff_integrable p (show 0 < (t*x)^2 by positivity) u
  rw [r.change_eq p (by positivity) u,← integral_indicator_one measurableSet_Iic,
    ← integral_indicator_one (s := Iic y) measurableSet_Iic,← integral_const_mul,
    ← integral_const_mul (r := 2*h^2)]
  have l := MassLaplace.supported.mp r.support
  exact ⟨integral_mono_ae ((r.interval_integrable x).const_mul _) i
      (l.mono fun _ w => (interval_bounds p a b u k w).1),
    integral_mono_ae i ((r.interval_integrable y).const_mul _)
      (l.mono fun _ w => (interval_bounds p a b u k w).2)⟩

end
end Theory.MassUV
