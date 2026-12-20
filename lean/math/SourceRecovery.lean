import math.SpatialExpansion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Recovering a continuous one-point field from compact sources

Stationarity identifies the first Dyson coefficient. Equality of that
coefficient against arbitrary spacetime tests gives equality almost
everywhere, then everywhere by continuity.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def realTest {g : ℝ × X → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) : Source X :=
  ⟨fun q => (g q : ℂ),Complex.ofRealCLM.contDiff.comp hg,hk.comp_left Complex.ofReal_zero⟩

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [FiniteDimensional ℝ X]

theorem real_smearing {g : ℝ × X → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {f : X → ℂ} (hf : Continuous f) :
    (∫ q, g q • f q.2) = ∫ t, smear (realTest hg hk) f t := by
  have hi : Integrable (fun q => g q • f q.2) :=
    (hg.continuous.smul (hf.comp continuous_snd)).integrable_of_hasCompactSupport hk.smul_right
  refine (integral_prod _ hi).trans ?_
  simp only [smear, realTest, Complex.real_smul, smul_eq_mul]

variable [Measure.IsOpenPosMeasure (volume : Measure X)]

theorem distinguish {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ J : Source X, (∫ t, smear J f t) = ∫ t, smear J g t) : f = g := by
  have a : Continuous (fun q : ℝ × X => f q.2) := hf.comp continuous_snd
  have b : Continuous (fun q : ℝ × X => g q.2) := hg.comp continuous_snd
  suffices (fun q : ℝ × X => f q.2) = (fun q => g q.2) from funext fun p => congrFun this (0,p)
  apply (a.ae_eq_iff_eq volume b).mp
  apply ae_eq_of_integral_contDiff_smul_eq a.locallyIntegrable b.locallyIntegrable
  intro u hu hk
  rw [real_smearing hu hk hf, real_smearing hu hk hg, h]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K}

theorem recover_mean (ha : Continuous A) (hb : Continuous B)
    (hv : ∀ t, F.U t v = v) (hw : ∀ t, G.U t w = w)
    (e : ∀ J : Source X, ∀ᶠ z in 𝓝 (0:ℂ),
      functional F A v (scale J z) = functional G B w (scale J z)) :
    mean A v = mean B w := by
  refine distinguish (mean_cont _ ha) (mean_cont _ hb) fun J => ?_
  obtain ⟨R,hr,h⟩ := covered J
  have q := congrFun (read_coefficients F G v w ha hb h (e J)) 1
  rw [first F v ha hv hr h, first G w hb hw hr h] at q
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) q

end
end Theory.SpatialSource
