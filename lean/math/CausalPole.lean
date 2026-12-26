import Mathlib
import math.Irreducible

/-!
# Boundary value of a simple pole

Use the Fourier convention exp(−2π i x t). The sign in x − iε selects
the positive half of the time line. Compute the regulated transform by
an absolutely convergent integral, then take the limit against arbitrary
Schwartz tests, including tests nonzero at the pole.
-/

namespace Theory.CausalPole
noncomputable section
open MeasureTheory Set Filter Topology Real
open Complex (I)
open scoped FourierTransform SchwartzMap
abbrev Test := 𝓢(ℝ, ℂ)
abbrev half : Measure ℝ := volume.restrict (Ioi 0)

local instance : half.HasTemperateGrowth := by
  obtain ⟨n,h⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure ℝ))
  exact ⟨n,h.mono_measure Measure.restrict_le_self⟩

def pole (ε x : ℝ) : ℂ := 1 / ((x : ℂ) - I * ε)
def kernel (ε x t : ℝ) :=
  Complex.exp ((-2 * (π : ℂ) * ((ε : ℂ) + x * I)) * t)
def damping (ε t : ℝ) := Complex.exp ((-2 * π * ε * t : ℝ) : ℂ)

theorem phase (ε x t : ℝ) : kernel ε x t =
    damping ε t * Complex.exp (↑(-2 * π * inner ℝ x t) * I) := by
  rw [kernel, damping, ← Complex.exp_add, Real.inner_apply]
  congr 1
  push_cast
  ring

theorem decay {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    (-2 * (π : ℂ) * ((ε : ℂ) + x * I)).re < 0 := by
  simp
  have := mul_pos Real.pi_pos he
  linarith

theorem nonzero {ε : ℝ} (he : 0 < ε) (x : ℝ) : (x : ℂ) - I * ε ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem transform {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    pole ε x = (2 * (π : ℂ) * I) * ∫ t, kernel ε x t ∂half := by
  unfold pole kernel half
  rw [integral_exp_mul_complex_Ioi (decay he x)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hn := nonzero he x
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hn' : (ε : ℂ) + x * I ≠ 0 := by
    intro hh
    have := decay he x
    rw [hh, mul_zero, Complex.zero_re] at this
    exact lt_irrefl _ this
  field_simp
  linear_combination (ε : ℂ) * Complex.I_sq

theorem joint (φ : Test) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun z : ℝ × ℝ => kernel ε z.1 z.2 * φ z.1) (volume.prod half) := by
  have h : Integrable (kernel ε 0) half := integrableOn_exp_mul_complex_Ioi (decay he 0) 0
  refine (φ.integrable.mul_prod h).mono ?_ (ae_of_all _ fun z => ?_)
  · have hc := φ.continuous
    apply Continuous.aestronglyMeasurable
    unfold kernel
    fun_prop
  · simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_of_eq (mul_comm _ _)

theorem integrable (φ : Test) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun x => pole ε x * φ x) := by
  have h := (joint φ he).integral_prod_left.const_mul (2 * (π : ℂ) * I)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [transform he, integral_mul_const, mul_assoc]

theorem pair (φ : Test) {ε : ℝ} (he : 0 < ε) :
    (∫ x, pole ε x * φ x) =
      (2 * (π : ℂ) * I) * ∫ t, damping ε t * 𝓕 (φ : ℝ → ℂ) t ∂half := by
  have hs := integral_integral_swap (f := fun x t => kernel ε x t * φ x) (joint φ he)
  have hf (t : ℝ) : (∫ x, kernel ε x t * φ x) = damping ε t * 𝓕 (φ : ℝ → ℂ) t := by
    rw [Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [phase, mul_assoc, smul_eq_mul])
  simp_rw [hf] at hs
  rw [← hs, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [transform he, integral_mul_const, mul_assoc])

def boundary : Test →L[ℂ] ℂ :=
  (2 * (π : ℂ) * I) • (SchwartzMap.integralCLM ℂ half).comp (SchwartzMap.fourierTransformCLM ℂ)

theorem limit (φ : Test) :
    Tendsto (fun ε : ℝ => ∫ x, pole ε x * φ x) (𝓝[>] 0) (𝓝 (boundary φ)) := by
  let f := SchwartzMap.fourierTransformCLM ℂ φ
  have hi : Integrable f half := f.integrable
  have h : Tendsto (fun ε : ℝ => ∫ t, damping ε t * f t ∂half) (𝓝[>] 0) (𝓝 (∫ t, f t ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (Eventually.of_forall fun ε => ?_) ?_ hi.norm ?_
    · have hc : Continuous (damping ε) := by unfold damping; fun_prop
      exact (hc.mul f.continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he' : 0 < ε := he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [norm_mul, damping, Complex.norm_exp, Complex.ofReal_re]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [pi_pos]) he'.le) ht'.le
    · apply ae_of_all
      intro t
      have hc : Continuous (fun ε => damping ε t * f t) := by unfold damping; fun_prop
      simpa [damping] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (h.const_mul (2 * (π : ℂ) * I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (pair φ (show 0 < ε from he)).symm

end
end Theory.CausalPole
