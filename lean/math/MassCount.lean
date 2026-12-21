import math.MassProbe
import math.MassCut

/-!
# From quadratic mass moments to counts on closed intervals

The test at squared radius two already proves local finiteness.
Forward and backward differences at squared radius one bracket
the count, before passing to any limit.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

def count (μ : Measure ℝ) (t : ℝ) := μ.real (Iic t⁻¹)

def change (μ : Measure ℝ) (t c h : ℝ) :=
  quadraticMoment μ t (c+2*h) - 2*quadraticMoment μ t (c+h) + quadraticMoment μ t c

variable {μ : Measure ℝ} {F : ℝ → ℝ} {c t h : ℝ}

theorem Law.cut_integrable (r : Law F μ) (p : 0 < t) :
    Integrable ((Iic t⁻¹).indicator (fun _ => (1:ℝ))) μ := by
  apply (r.square_integrable p (by norm_num : (0:ℝ) < 2)).mono'
    (aestronglyMeasurable_const.indicator measurableSet_Iic)
  filter_upwards [MassLaplace.supported.mp r.support] with x a
  by_cases b : x ≤ t⁻¹
  · rw [indicator_of_mem (show x ∈ Iic t⁻¹ from b),norm_one]
    have g : t*x ≤ 1 := by rw [mul_comm,← le_div_iff₀ p,one_div]; exact b
    have y : (t*x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (mul_nonneg p.le a) g 2
    exact one_le_pow₀ (le_trans (by linarith : 1 ≤ 2-(t*x)^2) (le_max_left _ _))
  rw [indicator_of_notMem (show x ∉ Iic t⁻¹ from b),norm_zero]
  exact sq_nonneg _

theorem Law.cumulative_finite (r : Law F μ) (p : 0 < t) : μ (Iic t⁻¹) ≠ ⊤ := by
  have b := (integrable_indicator_iff measurableSet_Iic).mp (r.cut_integrable p)
  have j : μ (Iic t⁻¹) < ⊤ := by simpa using b
  exact j.ne

theorem Law.diff_integrable (r : Law F μ) (p : 0 < t) (a : 0 < c) (u : 0 < h) :
    Integrable (fun x => diff c h ((t*x)^2)) μ :=
  ((r.square_integrable p (show 0 < c+2*h by positivity)).sub
    ((r.square_integrable p (show 0 < c+h by positivity)).const_mul 2)).add
      (r.square_integrable p a)

theorem Law.change_eq (r : Law F μ) (p : 0 < t) (a : 0 < c) (u : 0 < h) :
    change μ t c h = ∫ x, diff c h ((t*x)^2) ∂μ := by
  have y := r.square_integrable p (show 0 < c+2*h by positivity)
  have z := (r.square_integrable p (show 0 < c+h by positivity)).const_mul 2
  have q : Integrable (fun x => square (c+2*h) ((t*x)^2) - 2*square (c+h) ((t*x)^2)) μ :=
    y.sub z
  rw [change,quadraticMoment,quadraticMoment,quadraticMoment,← integral_const_mul,← integral_sub y z,
    ← integral_add q (r.square_integrable p a)]
  rfl

theorem Law.bracket (r : Law F μ) (p : 0 < t) (u : 0 < h) (v : 0 < 1-2*h) :
    change μ t (1-2*h) h ≤ 2*h^2 * count μ t ∧
    2*h^2 * count μ t ≤ change μ t 1 h := by
  have k := (r.cut_integrable p).const_mul (2*h^2)
  rw [r.change_eq p v u,r.change_eq p one_pos u,count,
    ← integral_indicator_one measurableSet_Iic,← integral_const_mul]
  have l := MassLaplace.supported.mp r.support
  exact ⟨integral_mono_ae (r.diff_integrable p v u) k
      (l.mono fun _ a => (slope_bounds u p a).1),
    integral_mono_ae k (r.diff_integrable p one_pos u)
      (l.mono fun _ a => (slope_bounds u p a).2)⟩

end
end Theory.MassUV
