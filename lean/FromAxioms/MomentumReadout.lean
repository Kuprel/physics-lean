import FromAxioms.CanonicalPair

/-!
# Position and momentum as two measured distributions on the line

Mathlib measures Fourier frequency in cycles per unit length. The
physical momentum read at frequency ξ is therefore 2πℏξ. Plancherel
applies both to the wave and to its centered momentum.
-/

namespace FromAxioms.MomentumReadout
open MeasureTheory SchwartzMap FourierTransform ComplexConjugate Real
open CanonicalPair CanonicalPair.Wave Uncertainty
noncomputable section

def transform (ψ : Wave) : Wave := 𝓕 (show 𝓢(ℝ, ℂ) from ψ)

def reading (hbar ξ : ℝ) := 2 * π * hbar * ξ

theorem plancherel (ψ φ : Wave) :
    inner ℂ (transform ψ) (transform φ) = inner ℂ ψ φ :=
  SchwartzMap.inner_fourier_toL2_eq (V := ℝ) (H := ℂ) ψ φ

theorem parseval (ψ : Wave) : ‖transform ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [Uncertainty.norm_sq_eq,plancherel,← Uncertainty.norm_sq_eq]

theorem normalized (ψ : Wave) (hψ : ∫ x, ‖ψ x‖ ^ 2 = 1) :
    ∫ ξ, ‖transform ψ ξ‖ ^ 2 = 1 := by
  rw [← Wave.norm_sq_eq,parseval,Wave.norm_sq_eq,hψ]

theorem diagonal (hbar : ℝ) (ψ : Wave) (ξ : ℝ) :
    transform (momentum hbar ψ) ξ = (reading hbar ξ : ℂ) * transform ψ ξ := by
  let f : 𝓢(ℝ, ℂ) := ψ
  have d : ⇑(derivCLM ℂ ℂ f) = deriv ⇑f := rfl
  have hd : Integrable (deriv ⇑f) := (derivCLM ℂ ℂ f).integrable
  change (𝓕 ((-(Complex.I * hbar)) • (derivCLM ℂ ℂ f))) ξ = _ * (𝓕 f) ξ
  rw [fourier_smul,smul_apply,fourier_coe,d,Real.fourier_deriv
    f.integrable f.differentiable hd,fourier_coe,reading]
  simp only [smul_eq_mul]
  push_cast
  linear_combination (-(2 * π * hbar * ξ * 𝓕 ⇑f ξ)) * Complex.I_sq

theorem mean_momentum (hbar : ℝ) (ψ : Wave) :
    mean (momentum hbar) ψ = ∫ ξ, reading hbar ξ * ‖transform ψ ξ‖ ^ 2 := by
  unfold mean
  rw [← plancherel,inner_def]
  have h (ξ : ℝ) : conj (transform ψ ξ) * transform (momentum hbar ψ) ξ =
      ((reading hbar ξ * ‖transform ψ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagonal]
    push_cast
    rw [← Complex.conj_mul']
    ring
  simp_rw [h,integral_complex_ofReal,Complex.ofReal_re]

theorem centered (hbar a : ℝ) (ψ : Wave) (ξ : ℝ) :
    transform (momentum hbar ψ - (a : ℂ) • ψ) ξ =
      ((reading hbar ξ - a : ℝ) : ℂ) * transform ψ ξ := by
  have e : transform (momentum hbar ψ - (a : ℂ) • ψ) ξ =
      transform (momentum hbar ψ) ξ - (a : ℂ) * transform ψ ξ := by
    change (𝓕 ((show 𝓢(ℝ, ℂ) from momentum hbar ψ) - (a : ℂ) •
      (show 𝓢(ℝ, ℂ) from ψ))) ξ = _
    change (fourierCLM ℂ _ ((_ : 𝓢(ℝ, ℂ)) - _)) ξ = _
    rw [map_sub,map_smul]
    rfl
  rw [e,diagonal,Complex.ofReal_sub,sub_mul]

theorem variance_momentum (hbar : ℝ) (ψ : Wave) :
    spread (momentum hbar) ψ ^ 2 =
      ∫ ξ, (reading hbar ξ - mean (momentum hbar) ψ) ^ 2 * ‖transform ψ ξ‖ ^ 2 := by
  unfold spread
  rw [← parseval,Wave.norm_sq_eq]
  congr 1
  funext ξ
  rw [centered,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem measured (hbar : ℝ) (ψ : Wave) (hψ : ∫ x, ‖ψ x‖ ^ 2 = 1) :
    |hbar| / 2 ≤
      √(∫ x, (x - (∫ y, y * ‖ψ y‖ ^ 2)) ^ 2 * ‖ψ x‖ ^ 2) *
      √(∫ ξ, (reading hbar ξ - (∫ η, reading hbar η * ‖transform ψ η‖ ^ 2)) ^ 2 *
        ‖transform ψ ξ‖ ^ 2) := by
  rw [← mean_position,← mean_momentum,← spread_position_sq,← variance_momentum,
    Real.sqrt_sq (show 0 ≤ spread position ψ from norm_nonneg _),
    Real.sqrt_sq (show 0 ≤ spread (momentum hbar) ψ from norm_nonneg _)]
  exact heisenberg hbar ψ hψ

end
end FromAxioms.MomentumReadout
