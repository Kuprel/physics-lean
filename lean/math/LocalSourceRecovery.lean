import math.SourceRecovery
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# One-point recovery with tests in an open spacetime region

Only real test shapes are needed. The complex amplitudes where the
two functionals agree may depend on the shape. They need only have
zero as an accumulation point.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def LocalAgreement (S : Set (ℝ × X)) (Z W : Source X → ℂ) : Prop :=
  ∀ (g : ℝ × X → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g), tsupport g ⊆ S →
    ∃ᶠ z in 𝓝[≠] (0:ℂ), Z (scale (realTest hg hk) z) = W (scale (realTest hg hk) z)

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]
    {S : Set (ℝ × X)}

theorem local_distinguish (hs : IsOpen S) {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b)
    (e : ∀ (g : ℝ × X → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g), tsupport g ⊆ S →
      (∫ t, smear (realTest hg hk) a t) = ∫ t, smear (realTest hg hk) b t) :
    ∀ q ∈ S, a q.2 = b q.2 := by
  let f (q : ℝ × X) := a q.2 - b q.2
  have c : Continuous f := (ha.comp continuous_snd).sub (hb.comp continuous_snd)
  have h : ∀ᵐ q ∂volume, q ∈ S → f q = 0 := by
    refine hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (c.locallyIntegrable.locallyIntegrableOn S) ?_
    intro g hg hk hsub
    have i {u : X → ℂ} (hu : Continuous u) : Integrable (fun q => g q • u q.2) :=
      (hg.continuous.smul (hu.comp continuous_snd)).integrable_of_hasCompactSupport hk.smul_right
    simp only [f, smul_sub, integral_sub (i ha) (i hb), real_smearing hg hk ha, real_smearing hg hk hb,
      e g hg hk hsub, sub_self]
  have he : EqOn f 0 S := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hs.measurableSet).mpr h) hs c.continuousOn continuousOn_const
  exact fun q hq => sub_eq_zero.mp (he hq)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K}

theorem local_mean (hs : IsOpen S) (ha : Continuous A) (hb : Continuous B)
    (hv : ∀ t, F.U t v = v) (hw : ∀ t, G.U t w = w)
    (e : LocalAgreement S (functional F A v) (functional G B w)) :
    ∀ q ∈ S, mean A v q.2 = mean B w q.2 := by
  apply local_distinguish hs (mean_cont _ ha) (mean_cont _ hb)
  intro g hg hk hsub
  obtain ⟨R,hr,h⟩ := covered (realTest hg hk)
  have a := (expansion F v ha h).analyticAt
  have b := (expansion G w hb h).analyticAt
  have q := congrFun (read_coefficients F G v w ha hb h
    ((a.frequently_eq_iff_eventually_eq b).mp (e g hg hk hsub))) 1
  rw [first F v ha hv hr h, first G w hb hw hr h] at q
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) q

end
end Theory.SpatialSource
