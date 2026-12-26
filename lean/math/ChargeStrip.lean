import math.ChargeWave
import math.ChargeRectangle
import math.WilsonFrequency

/-!
# Analytic continuation in the boost parameter on a finite rectangle
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open BoostAxis
open scoped ComplexConjugate
variable {r t : ℝ} {z : ℂ} {p : V} {ν : Measure V} [IsFiniteMeasure ν]

def response (ν : Measure V) (r t : ℝ) (z : ℂ) :=
  ∫ p, wave r t z p ∂ν

theorem wave_measurable (r t : ℝ) (z : ℂ) : Measurable (wave r t z) := by
  unfold wave argument multiplier
  fun_prop

theorem wave_integrable (h : ∀ᵐ p ∂ν, future p) (q : 0 ≤ r) (t : ℝ) (u : z.im ∈ Icc 0 π) :
    Integrable (wave r t z) ν :=
  Integrable.of_bound (wave_measurable _ _ _).aestronglyMeasurable 2
    (h.mono fun _ e => wave_bound q t u e)

theorem response_bound (h : ∀ᵐ p ∂ν, future p) (q : 0 ≤ r) (t : ℝ) (u : z.im ∈ Icc 0 π) :
    ‖response ν r t z‖ ≤ ν.real univ * 2 := by
  exact (norm_integral_le_of_norm_le (integrable_const (2:ℝ))
    (h.mono fun _ e => wave_bound q t u e)).trans_eq (by rw [integral_const,smul_eq_mul])

theorem response_analytic (h : ∀ᵐ p ∂ν, future p) (q : 0 ≤ r) (t : ℝ)
    (u : z.im ∈ Ioo 0 π) : DifferentiableAt ℂ (response ν r t) z := by
  let F (w : ℂ) (p : V) := if future p then wave r t w p else 0
  have g (w : ℂ) : F w =ᵐ[ν] wave r t w := h.mono fun _ e => ite_eq_left e
  have y : response ν r t = fun w => ∫ p, F w p ∂ν :=
    funext fun w => integral_congr_ae (g w).symm
  rw [y]
  have j : Complex.im ⁻¹' Ioo 0 π ∈ 𝓝 z :=
    (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds u
  refine WilsonFrequency.analytic_integral j (fun w _ =>
    (wave_measurable _ _ w).aestronglyMeasurable.congr (g w).symm) ?_
      (integrable_const (2:ℝ)) ?_
  · intro p w _
    by_cases e : future p
    · simp only [F,ite_eq_left e]
      exact (wave_derivative _ _ _ _).differentiableAt
    simp only [F,ite_eq_right e]
    exact differentiableAt_const _
  intro p w a
  unfold F
  split
  · exact wave_bound q t (Ioo_subset_Icc_self a) ‹future p›
  simp

theorem response_regular (h : ∀ᵐ p ∂ν, future p) (q : 0 ≤ r) (t K : ℝ) :
    DiffContOnCl ℂ (response ν r t) (rectangle K) := by
  have e : closure (rectangle K) ⊆ Complex.im ⁻¹' Icc 0 π :=
    closure_minimal (fun _ h => Ioo_subset_Icc_self h.2)
      (isClosed_Icc.preimage Complex.continuous_im)
  exact ⟨fun _ u => (response_analytic h q t u.2).differentiableWithinAt,
    continuousOn_of_dominated (fun z _ => (wave_measurable r t z).aestronglyMeasurable)
      (fun z u => h.mono fun _ p => wave_bound q t (e u) p) (integrable_const (2:ℝ))
      (ae_of_all _ fun p => (show Continuous (fun z => wave r t z p) from
        (show Differentiable ℂ _ from
          fun z => (wave_derivative r t z p).differentiableAt).continuous).continuousOn)⟩

theorem response_edges (ν : Measure V) (r t : ℝ) {z : ℂ} (h : z.im = 0 ∨ z.im = π) :
    ‖response ν r t z‖ = ‖response ν r t z.re‖ := by
  rcases h with j|j
  · have e : (z.re:ℂ) = z := by simpa [j] using Complex.re_add_im z
    rw [e]
  have e : (z.re:ℂ) + π*Complex.I = z := by simpa [j] using Complex.re_add_im z
  conv_lhs => rw [← e]
  simp only [response,wave_high,integral_conj,RCLike.norm_conj]

end
end Theory.ChargeDecay
