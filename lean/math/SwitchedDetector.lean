import Mathlib
import math.Irreducible

/-! # Smoothly switched two-level detector in a stationary state

Time is physical proper time. Frequencies in F are angular, while the
Fourier transform on Schwartz space uses cycles per unit time.
-/
namespace Theory.SwitchedDetector
open MeasureTheory Filter Topology Real
open scoped SchwartzMap FourierTransform
noncomputable section
abbrev Test := 𝓢(ℝ,ℂ)

/-- Spectral response per unit duration for switching χ(t/T). A common
constant from the coupling and transition matrix element is suppressed. -/
def response (χ : Test) (F : ℝ → ℝ) (ω T : ℝ) :=
  (∫ v : ℝ, ‖𝓕 (fun t : ℝ => χ (t/T)) v‖^2 * F (ω-2*π*v)) / T

def mass (χ : Test) := ∫ t, ‖χ t‖^2

theorem positive {χ : Test} (h : χ ≠ 0) : 0 < mass χ := by
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 0 := by
    by_contra! he
    exact h (by ext x; exact he x)
  exact integral_pos_of_integrable_nonneg_ne_zero (χ.continuous.norm.pow 2)
    (χ.memLp 2 (by norm_num) volume |>.integrable_norm_pow (by norm_num))
    (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

theorem stretch (χ : Test) {T : ℝ} (ht : 0 < T) (v : ℝ) :
    𝓕 (fun t : ℝ => χ (t/T)) v = T • 𝓕 χ (T*v) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,← abs_of_pos ht,
    ← Measure.integral_comp_inv_mul_left]
  rw [abs_of_pos ht]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [div_eq_inv_mul, show -2*π*(T⁻¹*t)*(T*v) = -2*π*t*v by field_simp]

theorem rescale (χ : Test) (F : ℝ → ℝ) (ω : ℝ) {T : ℝ} (ht : 0 < T) :
    response χ F ω T = ∫ u, ‖𝓕 χ u‖^2 * F (ω-2*π*u/T) := by
  let g := fun u => ‖𝓕 χ u‖^2 * F (ω-2*π*u/T)
  have e (v : ℝ) : ‖𝓕 (fun t : ℝ => χ (t/T)) v‖^2 * F (ω-2*π*v) = T^2 * g (T*v) := by
    rw [stretch χ ht,norm_smul,Real.norm_of_nonneg ht.le]
    unfold g
    rw [show 2*π*(T*v)/T = 2*π*v by field_simp]
    ring
  unfold response
  simp_rw [e]
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (by positivity),
    smul_eq_mul]
  change _ = ∫ u, g u
  field_simp

theorem majorant (ψ : Test) (A B : ℝ) :
    Integrable (fun x => ‖ψ x‖^2 * (A+B*‖x‖)) := by
  have h : Integrable (fun x => ‖x‖*‖ψ x‖) := by
    simpa using ψ.integrable_pow_mul volume 1
  have hs : Integrable (fun x => ‖ψ x‖^2) :=
    (ψ.memLp 2 (by norm_num) volume).integrable_norm_pow (by norm_num)
  have hw : Integrable (fun x => ‖x‖*‖ψ x‖^2) := by
    refine (h.mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity),sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ψ.norm_le_seminorm ℝ x) (by positivity)
  convert! (hs.mul_const A).add (hw.mul_const B) using 1
  ext x
  simp only [Pi.add_apply]
  ring

/-- Linear growth suffices. Only continuity at the actual gap is used. -/
theorem long_time (χ : Test) (F : ℝ → ℝ) (ω A : ℝ) (hm : Measurable F)
    (hf : ContinuousAt F ω) (h : ∀ x, ‖F x‖ ≤ A + ‖x‖) :
    Tendsto (response χ F ω) atTop (𝓝 (mass χ * F ω)) := by
  have hlim : Tendsto (fun T : ℝ => ∫ u, ‖𝓕 χ u‖^2 * F (ω-2*π*u/T))
      atTop (𝓝 (∫ u, ‖𝓕 χ u‖^2 * F ω)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖𝓕 χ x‖^2 * (A+‖ω‖+2*π*‖x‖)) ?_ ?_ (majorant _ _ _) ?_
    · filter_upwards with T
      exact (((𝓕 χ).continuous.norm.pow 2).measurable.mul
        (hm.comp (f := fun u => ω-2*π*u/T) (by fun_prop))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      filter_upwards with u
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((h _).trans ?_) (sq_nonneg _)
      rw [add_assoc]
      refine add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add le_rfl ?_))
      rw [norm_div,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
        Real.norm_of_nonneg (by linarith : 0 ≤ T)]
      exact div_le_self (by positivity) hT
    · filter_upwards with u
      have ha : Tendsto (fun T : ℝ => ω-2*π*u/T) atTop (𝓝 ω) := by
        simpa using (tendsto_const_nhds (x := ω)).sub
          ((tendsto_const_nhds (x := 2*π*u)).div_atTop tendsto_id)
      exact (hf.tendsto.comp ha).const_mul _
  rw [integral_mul_const,SchwartzMap.integral_norm_sq_fourier] at hlim
  exact hlim.congr' ((eventually_gt_atTop (0:ℝ)).mono
    fun _ ht => (rescale χ F ω ht).symm)

end
end Theory.SwitchedDetector
