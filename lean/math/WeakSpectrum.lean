import Mathlib
import math.Irreducible

/-!
# The zero-mass part of a static spectral response

An arbitrary positive measure of masses supplies the static Green
function of a superposition of free modes. Finiteness is required
only at one nonzero momentum. The limiting calculation does not assume
a massless atom, a mass gap or a finite total spectral weight.
-/
namespace Theory.WeakField
noncomputable section
open Filter Topology MeasureTheory

def weight (m : ℝ) := (1 + m^2)⁻¹
def green (μ : Measure ℝ) (t : ℝ) := ∫ m, (t^2 + m^2)⁻¹ ∂μ

theorem weighted_bound {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (m : ℝ) :
    ‖t^2 * (t^2 + m^2)⁻¹‖ ≤ weight m := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), weight]
  have hp : t^2 ≤ 1 := pow_le_one₀ ht.le h1
  field_simp
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg m)]

theorem green_integrable {μ : Measure ℝ} (hw : Integrable weight μ) {t : ℝ}
    (ht : 0 < t) (h1 : t ≤ 1) : Integrable (fun m : ℝ => (t^2 + m^2)⁻¹) μ := by
  have h : Integrable (fun m : ℝ => t^2 * (t^2 + m^2)⁻¹) μ :=
    hw.mono' (by fun_prop) (ae_of_all _ (weighted_bound ht h1))
  convert h.const_mul (t^2)⁻¹ using 1
  funext m
  exact (inv_mul_cancel_left₀ (by positivity : t^2 ≠ 0) _).symm

theorem green_limit {μ : Measure ℝ} (hw : Integrable weight μ) :
    Tendsto (fun t : ℝ => t^2 * green μ t) (𝓝[>] 0) (𝓝 (μ.real {0})) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simp only [green, ← integral_const_mul, ← integral_indicator_one (measurableSet_singleton (0:ℝ))]
  apply tendsto_integral_filter_of_dominated_convergence weight _ _ hw
  · apply ae_of_all
    intro m
    by_cases hm : m = 0
    · subst m
      simp only [Set.indicator_of_mem (Set.mem_singleton (0:ℝ)), Pi.one_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t h
      exact (mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt h))).symm
    · rw [Set.indicator_of_notMem (by simpa using hm : m ∉ ({0} : Set ℝ))]
      simpa using (ht.pow 2).mul (((ht.pow 2).add_const (m^2)).inv₀
        (by simpa using pow_ne_zero 2 hm))
  · exact Eventually.of_forall fun t => by fun_prop
  · filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one] with t h h'
    exact ae_of_all _ (weighted_bound h h')

end
end Theory.WeakField
