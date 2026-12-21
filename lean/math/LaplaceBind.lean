import math.LaplaceMeasure

/-!
# Superposition of measurable families of Laplace laws

Using the nonnegative integral first keeps the finiteness requirements
visible. No interchange needs integrability at time zero.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

variable {K : ℝ → Measure ℝ} {W : ℝ → ℝ → ℝ}

theorem bind_reading (k : Measurable K) (r : ∀ᵐ x ∂μ, Represents (W x) (K x))
    (p : 0 < t) (u : Integrable (fun x => W x t) μ) :
    (∫⁻ y, ENNReal.ofReal (exp (-t*y)) ∂μ.bind K) =
      ENNReal.ofReal (∫ x, W x t ∂μ) := by
  have b : 0 ≤ᵐ[μ] (fun x => W x t) := by
    filter_upwards [r] with x h
    change 0 ≤ W x t
    rw [h.value t p]
    exact integral_nonneg fun _ => (exp_pos _).le
  rw [Measure.lintegral_bind k.aemeasurable (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal u b]
  refine lintegral_congr_ae ?_
  filter_upwards [r] with x h
  rw [h.value t p,ofReal_integral_eq_lintegral_ofReal (h.finite _ p)
    (ae_of_all _ fun _ => (exp_pos _).le)]

theorem bind_law (k : Measurable K) (r : ∀ᵐ x ∂μ, Represents (W x) (K x))
    (j : ∀ t, 0 < t → Integrable (fun x => W x t) μ)
    (e : ∀ t, 0 < t → F t = ∫ x, W x t ∂μ) :
    Represents F (μ.bind K) := by
  refine ⟨?_,fun t p => ?_,fun t p => ?_⟩
  · have u : μ.bind K (Iio 0) = 0 := by
      rw [Measure.bind_apply measurableSet_Iio k.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [r] with x h
      have y := h.support
      rw [ae_iff] at y
      simpa only [not_le] using! y
    rw [ae_iff]
    simp only [not_le]
    exact u
  · refine ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => (exp_pos _).le)).mpr ?_⟩
    rw [bind_reading k r p (j _ p)]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le)
    (by fun_prop),bind_reading k r p (j _ p),e t p, ENNReal.toReal_ofReal]
  refine integral_nonneg_of_ae ?_
  filter_upwards [r] with x h
  rw [h.value t p]
  exact integral_nonneg fun _ => (exp_pos _).le

end
end Theory.LaplaceTests
