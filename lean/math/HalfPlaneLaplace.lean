import math.TemperedRay

/-!
# Positive imaginary time is the Laplace transform of the boundary spectrum

The boundary need only be known on the real translates of a single
Schwartz test. Its law can be any finite positive energy measure.
-/
namespace Theory.TraceHeat
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open HalfPlaneIdentity

def value (ν : Measure ℝ) (r : ℝ) := ∫ E, Real.exp (-r * E) ∂ν

def transform (ν : Measure ℝ) (z : ℂ) :=
  ∫ E, Complex.exp (z * (max E 0 : ℝ) * Complex.I) ∂ν

variable {ν : Measure ℝ}

theorem unit_bound {z : ℂ} (h : 0 ≤ z.im) (E : ℝ) :
    ‖Complex.exp (z * (max E 0 : ℝ) * Complex.I)‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_I_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  exact neg_nonpos.mpr (mul_nonneg h (le_max_right _ _))

variable [IsFiniteMeasure ν]

theorem analytic (ν : Measure ℝ) [IsFiniteMeasure ν] :
    DifferentiableOn ℂ (transform ν) above := by
  intro z hz
  exact (WilsonFrequency.analytic_integral
    (F := fun w E => Complex.exp (w * (max E 0 : ℝ) * Complex.I)) (upper_open.mem_nhds hz)
    (fun _ _ => by fun_prop) (fun _ _ _ => by fun_prop)
    (integrable_const (μ := ν) (1:ℝ)) (fun E _ h => unit_bound (le_of_lt h) E)).differentiableWithinAt

theorem boundary (p : ∀ᵐ E ∂ν, 0 ≤ E) (w : ℂ) (a : w.im = 0) :
    Tendsto (transform ν) (𝓝[above] w) (𝓝 (charFun ν w.re)) := by
  rw [charFun_apply_real]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun _ => by fun_prop) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ae_of_all _ fun E => unit_bound (le_of_lt hz) E
  filter_upwards [p] with E h
  rw [max_eq_left h,show (w.re : ℂ) = w by apply Complex.ext <;> simp [a]]
  exact (show Continuous (fun z : ℂ => Complex.exp (z * E * Complex.I)) by fun_prop).continuousAt
    |>.continuousWithinAt

omit [IsFiniteMeasure ν] in
theorem imaginary (p : ∀ᵐ E ∂ν, 0 ≤ E) (r : ℝ) :
    transform ν ⟨0,r⟩ = (value ν r : ℂ) := by
  rw [value,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [p] with E e
  rw [max_eq_left e,Complex.ofReal_exp]
  congr 1
  apply Complex.ext <;> simp

theorem recover {f : ℂ → ℂ} (p : ∀ᵐ E ∂ν, 0 ≤ E)
    (d : DifferentiableOn ℂ f above)
    (b : ∀ z : ℂ, z.im = 0 → Tendsto f (𝓝[above] z) (𝓝 (charFun ν z.re)))
    {r : ℝ} (hr : 0 < r) :
    f ⟨0,r⟩ = (value ν r : ℂ) := by
  have e := HalfPlaneIdentity.unique (d.sub (analytic ν)) fun z hz => by
    have q := (b z hz).sub (boundary p z hz)
    rw [sub_self] at q
    exact q
  rw [← imaginary p]
  exact sub_eq_zero.mp (e (show (⟨0,r⟩ : ℂ) ∈ above from hr))

theorem finite (p : ∀ᵐ E ∂ν, 0 ≤ E) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun E => Real.exp (-r * E)) ν := by
  apply (integrable_const (μ := ν) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [p] with E e
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) e

theorem vanishes (p : ∀ᵐ E ∂ν, 0 < E) : Tendsto (value ν) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun _ => by fun_prop) ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    filter_upwards [p] with E e
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) e.le
  filter_upwards [p] with E h
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const h)

end
end Theory.TraceHeat
