import math.SheetSignal
import math.ResetPrincipal
import math.ResetCovariance
import math.ResetDamping
import math.ResetDetector
import math.ResetSwap
import math.ResetOptics

/-!
# The vacuum as a projection on position-space smearings

Identify the inverse Fourier integral for an integrable L² vector by
testing against smooth compactly supported functions. No smoothness
of the frequency cut is required.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def filled (f : H) : H := 𝓕⁻ (sea (𝓕 f))

theorem filled_inner (u w : H) : ⟪u,filled w⟫_ℂ = ⟪𝓕 u,sea (𝓕 w)⟫_ℂ := by
  rw [← Lp.inner_fourier_eq u (filled w),filled,fourier_fourierInv_eq]

theorem filled_sym (u w : H) : ⟪filled u,w⟫_ℂ = ⟪u,filled w⟫_ℂ := by
  rw [filled_inner,← Lp.inner_fourier_eq (filled u) w,filled,fourier_fourierInv_eq,vacuum.symm]

theorem filled_idem (f : H) : filled (filled f) = filled f := by
  rw [filled,filled,fourier_fourierInv_eq,vacuum.idem]

theorem filled_add (u w : H) : filled (u+w) = filled u + filled w := by
  simp [filled]

theorem filled_smul (c : ℂ) (u : H) : filled (c • u) = c • filled u := by
  simp [filled]

theorem inverse_ae {k : ℝ → ℂ} (hi : Integrable k) {u : H} (hu : ⇑u =ᵐ[volume] k) :
    ⇑(𝓕⁻ u : H) =ᵐ[volume] NullFermion.wave k := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (NullFermion.wave_cont hi).locallyIntegrable
  intro g hg hc
  have he : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) := by fun_prop
  let t := he.toSchwartzMap hd
  have ho := NullFermion.overlap t hi hu
  have hl : NullFermion.mode t = 𝓕 (t.toLp 2 volume) := (SchwartzMap.toLp_fourier_eq t).symm
  have hw : ⟪𝓕 (t.toLp 2 volume),u⟫_ℂ = ⟪t.toLp 2 volume, 𝓕⁻ u⟫_ℂ := by
    rw [← Lp.inner_fourier_eq (t.toLp 2 volume) (𝓕⁻ u),fourier_fourierInv_eq]
  rw [hl,hw,L2.inner_def] at ho
  have tg (x : ℝ) : t x = (g x : ℂ) := rfl
  trans ∫ x, ⟪(t.toLp 2 volume) x,(𝓕⁻ u : H) x⟫_ℂ
  · apply integral_congr_ae
    filter_upwards [t.coeFn_toLp two_ne_zero volume] with x hx
    rw [hx,tg,RCLike.inner_apply,Complex.conj_ofReal,mul_comm,Complex.real_smul]
  rw [ho]
  simp only [tg,Complex.conj_ofReal,Complex.real_smul]



end
end Theory.LocalReset
