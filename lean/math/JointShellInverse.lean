import math.JointShellDyadic

/-!
# Summing the inverse fourth moment at small masses

Each dyadic interval contributes at most a fixed multiple of the
comparing measure on that same interval. This gives summability
even at the endpoint exponent four.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {μ ν : Measure ℝ} {C : ℝ}

theorem Control.integrable_band (h : Control μ ν C) (i : ℕ) :
    IntegrableOn (fun x => (x^4)⁻¹) (band i) μ := by
  refine (show IntegrableOn (fun _ => (small (i+1)^4)⁻¹) (band i) μ from integrableOn_const (h.finite_band i)).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (band i) from measurableSet_Ioc)] with x b
  exact band_bound _ b

theorem Control.band_cost (h : Control μ ν C) (i : ℕ) :
    ∫ x in band i, ‖(x^4)⁻¹‖ ∂μ ≤ 16*C * ν.real (band i) := by
  have j := h.estimate _ (small_pos i) (small_le i) _ measurableSet_Ioc (band_subset i)
  have p := small_pos i
  calc
    _ ≤ ∫ _x in band i, (small (i+1)^4)⁻¹ ∂μ := by
      refine integral_mono_ae (h.integrable_band i).norm (integrableOn_const (h.finite_band i)) ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet (band i) from measurableSet_Ioc)] with x b
      exact band_bound _ b
    _ ≤ (C * small i ^ 4 * ν.real (band i)) * (small (i+1)^4)⁻¹ := by
      rw [setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right j (by positivity)
    _ = _ := by
      rw [small_next]
      field_simp
      ring

theorem Control.inverse_fourth (h : Control μ ν C) :
    IntegrableOn (fun x => (x^4)⁻¹) (Ioc 0 1) μ := by
  let := h.finite
  have a : Summable (fun i => ν.real (band i)) := by
    have b := hasSum_integral_iUnion (s:=band) (fun _ => measurableSet_Ioc) bands_disjoint
      (integrable_const (μ:=ν) (1:ℝ)).integrableOn
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using b.summable
  exact (integrableOn_iUnion_of_summable_integral_norm (fun i => h.integrable_band i)
    (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (h.band_cost)
      (a.mul_left (16*C)))).mono_set bands

end
end Theory.JointShell
